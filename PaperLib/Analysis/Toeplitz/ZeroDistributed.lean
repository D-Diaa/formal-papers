module

public import PaperLib.Analysis.Toeplitz.BlockDistribution

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Zero-Distributed Matrix Sequences

This module develops the theory of zero-distributed matrix sequences (`{Z_n}_n ~_σ 0`): equivalence
with scalar and matrix-valued zero singular-value symbols, the singular-value tail characterization,
the rank-plus-small-norm decomposition theorem, and the Schatten-`p` (`1 ≤ p < ∞`) and spectral-norm
(`p = ∞`) sufficient criteria. All proofs use standard Lean axioms.

## Main declarations

* `Matrix.IsZeroDistributed`, `Matrix.isZeroDistributed_def`: asymptotic singular-value
  distribution concentrated at `0`.
* `Matrix.isZeroDistributed_iff_hasSymbolSingularValueDist` and
  `Matrix.isZeroDistributed_iff_hasMatrixSymbolSingularValueDist`: equivalence with scalar `0`
  and `r × r` zero matrix symbols on `MeasureTheory.symmPiBox`.
* `Matrix.isZeroDistributed_iff_tendsto_card_singularValues_gt_div`: singular-value tail
  characterization (fraction of singular values exceeding `ε` tends to `0` for every `ε > 0`).
* `Matrix.isZeroDistributed_iff_exists_rank_add_norm`: characterization `Z n = R n + N n` with
  `rank (R n) / d n → 0` and `‖N n‖ → 0`.
* `Matrix.isZeroDistributed_of_schattenNorm` and `Matrix.isZeroDistributed_of_l2_opNorm`:
  Schatten-`p` (`1 ≤ p`) and spectral-norm (`p = ∞`) sufficient criteria.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator

namespace Matrix

section ZeroDistributed

/-- A matrix-sequence `Z` is **zero-distributed** along filter `l` if its singular-value averages
converge to `F 0` for every continuous compactly supported test function `F : ℝ → ℂ`. -/
def IsZeroDistributed {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (Z : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) : Prop :=
  ∀ F : ℝ → ℂ, Continuous F → HasCompactSupport F →
    Tendsto (fun i ↦ (d i : ℂ)⁻¹ * ∑ j : Fin (d i), F ((Z i).toEuclideanLin.singularValues j))
      l (𝓝 (F 0))

/-- Definitional characterization of `Matrix.IsZeroDistributed`. -/
theorem isZeroDistributed_def {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (Z : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    IsZeroDistributed l d Z ↔
      ∀ F : ℝ → ℂ, Continuous F → HasCompactSupport F →
        Tendsto (fun i ↦ (d i : ℂ)⁻¹ * ∑ j : Fin (d i), F ((Z i).toEuclideanLin.singularValues j))
          l (𝓝 (F 0)) := by
  rfl

private lemma singularValues_zero_matrix {n : ℕ} (j : ℕ) :
    ((0 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin).singularValues j = 0 := by
  rw [map_zero, LinearMap.singularValues_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- Zero distribution is equivalent to `Matrix.HasSymbolSingularValueDist` with scalar symbol `0`
on `MeasureTheory.symmPiBox 1`. -/
theorem isZeroDistributed_iff_hasSymbolSingularValueDist {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (Z : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    IsZeroDistributed l d Z ↔
      HasSymbolSingularValueDist l d Z (MeasureTheory.symmPiBox 1) 0 := by
  have hfunc (F : ℝ → ℂ) :
      MeasureTheory.symbolIntegralFunctional (MeasureTheory.symmPiBox 1)
        (fun x ↦ ‖(0 : (Fin 1 → ℝ) → ℂ) x‖) F = F 0 := by
    rw [MeasureTheory.symbolIntegralFunctional_apply]
    simp only [Pi.zero_apply, norm_zero, setIntegral_const, MeasureTheory.volume_real_symmPiBox,
      pow_one, Complex.real_smul]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    rw [← mul_assoc]
    have hcast : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; rfl
    rw [hcast, inv_mul_cancel₀ hpi, one_mul]
  simp only [isZeroDistributed_def, hasSymbolSingularValueDist_def,
    hasFunctionalSingularValueDist_def, hfunc]

/-- For any `k : ℕ` and `r ≥ 1`, zero distribution is equivalent to
`Matrix.HasMatrixSymbolSingularValueDist` with the `r × r` zero matrix symbol on `symmPiBox k`. -/
theorem isZeroDistributed_iff_hasMatrixSymbolSingularValueDist {ι : Type*} (l : Filter ι)
    (d : ι → ℕ) (Z : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) {k r : ℕ} (hr : 0 < r) :
    IsZeroDistributed l d Z ↔
      HasMatrixSymbolSingularValueDist l d Z (MeasureTheory.symmPiBox k)
        (0 : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) := by
  have hfunc (F : ℝ → ℂ) :
      MeasureTheory.matrixSymbolSingularValueFunctional (MeasureTheory.symmPiBox k)
        (0 : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) F = F 0 := by
    rw [MeasureTheory.matrixSymbolSingularValueFunctional_apply]
    simp only [Pi.zero_apply, singularValues_zero_matrix, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    rw [← mul_assoc, inv_mul_cancel₀ hr0, one_mul, setIntegral_const,
      MeasureTheory.volume_real_symmPiBox, Complex.real_smul, ← mul_assoc]
    have hpi : ((2 * Real.pi) ^ k : ℂ) ≠ 0 :=
      pow_ne_zero k (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    have hcast : (((2 * Real.pi) ^ k : ℝ) : ℂ) = ((2 * Real.pi) ^ k : ℂ) := by push_cast; rfl
    rw [hcast, inv_mul_cancel₀ hpi, one_mul]
  simp only [isZeroDistributed_def, hasMatrixSymbolSingularValueDist_def,
    hasFunctionalSingularValueDist_def, hfunc]

private lemma hasCompactSupport_of_vanish_outside_ball_real {F : ℝ → ℂ} {R : ℝ}
    (hvanish : ∀ x : ℝ, R < ‖x‖ → F x = 0) : HasCompactSupport F := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact not_lt.mp fun hlt ↦ hx (hvanish x hlt)

/-- **Singular-value tail characterization**: a matrix-sequence `{Z i}` with eventually positive
dimensions `d i` is zero-distributed iff for every `ε > 0`, the fraction of singular values
exceeding `ε` tends to `0`. -/
theorem isZeroDistributed_iff_tendsto_card_singularValues_gt_div {ι : Type*}
    {l : Filter ι} {d : ι → ℕ} (hd_pos : ∀ᶠ i in l, 0 < d i)
    {Z : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} :
    IsZeroDistributed l d Z ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦
          ((Finset.univ.filter fun j : Fin (d i) ↦
            ε < (Z i).toEuclideanLin.singularValues j).card : ℝ) / (d i : ℝ)) l (𝓝 0) := by
  constructor
  · intro hZ ε hε
    let F : ℝ → ℂ := fun t ↦ ((max (0 : ℝ) (1 - |t| / ε) : ℝ) : ℂ)
    have hFc : Continuous F :=
      Complex.continuous_ofReal.comp
        (continuous_const.max (continuous_const.sub (continuous_abs.div_const ε)))
    have hFs : HasCompactSupport F := by
      refine hasCompactSupport_of_vanish_outside_ball_real (R := ε) fun t ht ↦ ?_
      rw [Real.norm_eq_abs] at ht
      have hge : 1 ≤ |t| / ε := (one_le_div hε).mpr ht.le
      simp [F, max_eq_left (sub_nonpos.mpr hge)]
    have hlim := hZ F hFc hFs
    have hF0 : F 0 = 1 := by simp [F]
    rw [hF0] at hlim
    have hre : Tendsto (fun i ↦
        1 - ((d i : ℂ)⁻¹ * ∑ j : Fin (d i), F ((Z i).toEuclideanLin.singularValues j)).re)
        l (𝓝 0) := by
      have h1 : Tendsto (fun i ↦
          ((d i : ℂ)⁻¹ * ∑ j : Fin (d i), F ((Z i).toEuclideanLin.singularValues j)).re)
          l (𝓝 (1 : ℝ)) := by
        have hc := Complex.continuous_re.continuousAt.tendsto.comp hlim
        simpa only [Function.comp_def, Complex.one_re] using hc
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hre
      (Filter.Eventually.of_forall fun i ↦ by positivity) ?_
    filter_upwards [hd_pos] with i hi
    have hdi_pos : (0 : ℝ) < d i := Nat.cast_pos.mpr hi
    have hre_eq :
        ((d i : ℂ)⁻¹ * ∑ j : Fin (d i), F ((Z i).toEuclideanLin.singularValues j)).re =
          (d i : ℝ)⁻¹ * ∑ j : Fin (d i),
            max (0 : ℝ) (1 - |(Z i).toEuclideanLin.singularValues j| / ε) := by
      have hsum_cast :
          ∑ j : Fin (d i), F ((Z i).toEuclideanLin.singularValues j) =
            ((∑ j : Fin (d i),
              max (0 : ℝ) (1 - |(Z i).toEuclideanLin.singularValues j| / ε) : ℝ) : ℂ) := by
        simp [F]
      rw [hsum_cast, show ((d i : ℂ)⁻¹ : ℂ) = (((d i : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_eq]
    have hsum_le :
        ∑ j : Fin (d i), max (0 : ℝ) (1 - |(Z i).toEuclideanLin.singularValues j| / ε) ≤
          ((Finset.univ.filter fun j : Fin (d i) ↦
            (Z i).toEuclideanLin.singularValues j ≤ ε).card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (d i) ↦ (Z i).toEuclideanLin.singularValues j ≤ ε)]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (d i) ↦
          (Z i).toEuclideanLin.singularValues j ≤ ε),
            max (0 : ℝ) (1 - |(Z i).toEuclideanLin.singularValues j| / ε) ≤
          ((Finset.univ.filter fun j : Fin (d i) ↦
            (Z i).toEuclideanLin.singularValues j ≤ ε).card : ℝ) := by
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin (d i) ↦
                (Z i).toEuclideanLin.singularValues j ≤ ε),
              max (0 : ℝ) (1 - |(Z i).toEuclideanLin.singularValues j| / ε)
            ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (d i) ↦
                (Z i).toEuclideanLin.singularValues j ≤ ε), (1 : ℝ) := by
              refine Finset.sum_le_sum fun j _ ↦ max_le (by norm_num) ?_
              have : 0 ≤ |(Z i).toEuclideanLin.singularValues j| / ε := by positivity
              linarith
          _ = _ := by simp
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (d i) ↦
          ¬(Z i).toEuclideanLin.singularValues j ≤ ε),
            max (0 : ℝ) (1 - |(Z i).toEuclideanLin.singularValues j| / ε) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hgt : ε < (Z i).toEuclideanLin.singularValues j :=
          not_le.mp (Finset.mem_filter.mp hj).2
        have hge : 1 ≤ |(Z i).toEuclideanLin.singularValues j| / ε := by
          rw [abs_of_nonneg ((Z i).toEuclideanLin.singularValues_nonneg j)]
          exact (one_le_div hε).mpr hgt.le
        exact max_eq_left (sub_nonpos.mpr hge)
      rw [h2, add_zero]
      exact h1
    have hcard_sum :
        ((Finset.univ.filter fun j : Fin (d i) ↦
          (Z i).toEuclideanLin.singularValues j ≤ ε).card : ℝ) +
        ((Finset.univ.filter fun j : Fin (d i) ↦
          ε < (Z i).toEuclideanLin.singularValues j).card : ℝ) = (d i : ℝ) := by
      have hnat := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (d i))))
        (p := fun j : Fin (d i) ↦ (Z i).toEuclideanLin.singularValues j ≤ ε)
      simp only [not_le, Finset.card_fin] at hnat
      exact_mod_cast hnat
    have hdiv_le :
        (d i : ℝ)⁻¹ * ∑ j : Fin (d i),
            max (0 : ℝ) (1 - |(Z i).toEuclideanLin.singularValues j| / ε) ≤
          1 - ((Finset.univ.filter fun j : Fin (d i) ↦
            ε < (Z i).toEuclideanLin.singularValues j).card : ℝ) / (d i : ℝ) := by
      calc (d i : ℝ)⁻¹ * ∑ j : Fin (d i),
              max (0 : ℝ) (1 - |(Z i).toEuclideanLin.singularValues j| / ε)
          ≤ (d i : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin (d i) ↦
              (Z i).toEuclideanLin.singularValues j ≤ ε).card : ℝ) := by gcongr
        _ = (d i : ℝ)⁻¹ * ((d i : ℝ) - ((Finset.univ.filter fun j : Fin (d i) ↦
              ε < (Z i).toEuclideanLin.singularValues j).card : ℝ)) := by
            congr 1; linarith
        _ = 1 - ((Finset.univ.filter fun j : Fin (d i) ↦
              ε < (Z i).toEuclideanLin.singularValues j).card : ℝ) / (d i : ℝ) := by
            field_simp [hdi_pos.ne']
    linarith
  · intro hcount F hFc hFs
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨M0, hM0⟩ := hFs.exists_bound_of_continuous hFc
    let M : ℝ := max (M0 + ‖F 0‖) 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ 1)
    have hF_diff_bound (t : ℝ) : ‖F t - F 0‖ ≤ M := by
      have h1 : ‖F t - F 0‖ ≤ ‖F t‖ + ‖F 0‖ := norm_sub_le (F t) (F 0)
      have h2 : ‖F t‖ ≤ M0 := hM0 t
      have h3 : M0 + ‖F 0‖ ≤ M := le_max_left _ 1
      linarith
    obtain ⟨ε, hε_pos, hε⟩ :=
      Metric.continuousAt_iff.mp (hFc.continuousAt (x := 0)) (η / 2) (by linarith)
    have hlim := hcount (ε / 2) (by linarith)
    have hsmall : ∀ᶠ i in l,
        ((Finset.univ.filter fun j : Fin (d i) ↦
          ε / 2 < (Z i).toEuclideanLin.singularValues j).card : ℝ) / (d i : ℝ) <
          (η / 2) / M :=
      hlim.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hd_pos, hsmall] with i hi hsm
    have hdi_pos : (0 : ℝ) < d i := Nat.cast_pos.mpr hi
    have hdi_ne : (d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
    rw [dist_eq_norm]
    have hrew : (d i : ℂ)⁻¹ * ∑ j : Fin (d i), F ((Z i).toEuclideanLin.singularValues j) - F 0 =
        (d i : ℂ)⁻¹ * ∑ j : Fin (d i), (F ((Z i).toEuclideanLin.singularValues j) - F 0) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hdi_ne, one_mul]
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    calc (d i : ℝ)⁻¹ * ‖∑ j : Fin (d i), (F ((Z i).toEuclideanLin.singularValues j) - F 0)‖
        ≤ (d i : ℝ)⁻¹ * ∑ j : Fin (d i), ‖F ((Z i).toEuclideanLin.singularValues j) - F 0‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (d i : ℝ)⁻¹ *
            ((d i : ℝ) * (η / 2) +
              ((Finset.univ.filter fun j : Fin (d i) ↦
                ε / 2 < (Z i).toEuclideanLin.singularValues j).card : ℝ) * M) := by
          gcongr
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin (d i) ↦ ε / 2 < (Z i).toEuclideanLin.singularValues j)]
          have hbig : ∑ j ∈ Finset.univ.filter (fun j : Fin (d i) ↦
                ε / 2 < (Z i).toEuclideanLin.singularValues j),
              ‖F ((Z i).toEuclideanLin.singularValues j) - F 0‖ ≤
              ((Finset.univ.filter fun j : Fin (d i) ↦
                ε / 2 < (Z i).toEuclideanLin.singularValues j).card : ℝ) * M := by
            calc ∑ j ∈ Finset.univ.filter (fun j : Fin (d i) ↦
                    ε / 2 < (Z i).toEuclideanLin.singularValues j),
                  ‖F ((Z i).toEuclideanLin.singularValues j) - F 0‖
                ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (d i) ↦
                    ε / 2 < (Z i).toEuclideanLin.singularValues j), M :=
                  Finset.sum_le_sum fun j _ ↦ hF_diff_bound _
              _ = _ := by simp
          have hlow : ∑ j ∈ Finset.univ.filter (fun j : Fin (d i) ↦
                ¬ε / 2 < (Z i).toEuclideanLin.singularValues j),
              ‖F ((Z i).toEuclideanLin.singularValues j) - F 0‖ ≤ (d i : ℝ) * (η / 2) := by
            calc ∑ j ∈ Finset.univ.filter (fun j : Fin (d i) ↦
                    ¬ε / 2 < (Z i).toEuclideanLin.singularValues j),
                  ‖F ((Z i).toEuclideanLin.singularValues j) - F 0‖
                ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (d i) ↦
                    ¬ε / 2 < (Z i).toEuclideanLin.singularValues j), (η / 2) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  have hle : (Z i).toEuclideanLin.singularValues j ≤ ε / 2 :=
                    not_lt.mp (Finset.mem_filter.mp hj).2
                  have hdist : dist ((Z i).toEuclideanLin.singularValues j) 0 < ε := by
                    rw [Real.dist_eq, sub_zero,
                      abs_of_nonneg ((Z i).toEuclideanLin.singularValues_nonneg j)]
                    linarith
                  rw [← dist_eq_norm]
                  exact (hε hdist).le
              _ = ((Finset.univ.filter fun j : Fin (d i) ↦
                    ¬ε / 2 < (Z i).toEuclideanLin.singularValues j).card : ℝ) * (η / 2) := by simp
              _ ≤ (d i : ℝ) * (η / 2) := by
                  gcongr
                  exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq
                    (Finset.card_fin (d i))
          linarith
      _ = η / 2 + (((Finset.univ.filter fun j : Fin (d i) ↦
            ε / 2 < (Z i).toEuclideanLin.singularValues j).card : ℝ) / (d i : ℝ)) * M := by
          field_simp [hdi_pos.ne']
      _ < η / 2 + ((η / 2) / M) * M := by gcongr
      _ = η := by field_simp [hM_pos.ne']; ring

/-- **Zero-distribution characterization (rank + small norm)**: a sequence `{Z n}` with eventually
positive dimensions `d n` is zero-distributed iff `Z n = R n + N n` with `rank (R n) / d n → 0`
and `‖N n‖ → 0` (in the Euclidean operator / spectral norm). -/
theorem isZeroDistributed_iff_exists_rank_add_norm {d : ℕ → ℕ}
    (hd_pos : ∀ᶠ n in atTop, 0 < d n)
    {Z : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℂ} :
    IsZeroDistributed atTop d Z ↔
      ∃ (R N : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℂ),
        (∀ n, Z n = R n + N n) ∧
        Tendsto (fun n ↦ ((R n).rank : ℝ) / (d n : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ‖N n‖) atTop (𝓝 0) := by
  classical
  constructor
  · intro hZ
    have hcount := (isZeroDistributed_iff_tendsto_card_singularValues_gt_div hd_pos).mp hZ
    have hK_ex (m : ℕ) : ∃ K : ℕ, ∀ n ≥ K, 0 < d n ∧
        ((Finset.univ.filter fun j : Fin (d n) ↦
          1 / ((m : ℝ) + 1) < (Z n).toEuclideanLin.singularValues j).card : ℝ) / (d n : ℝ) <
          1 / ((m : ℝ) + 1) := by
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hev := hd_pos.and ((hcount (1 / ((m : ℝ) + 1)) hm_pos).eventually (gt_mem_nhds hm_pos))
      exact eventually_atTop.mp hev
    choose K hK using hK_ex
    let M : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) (K 0) (fun m prev ↦ max (prev + 1) (K (m + 1)))
    have hM_step (m : ℕ) : M m + 1 ≤ M (m + 1) := le_max_left _ _
    have hM_ge_K (m : ℕ) : K m ≤ M m := by
      cases m with
      | zero => exact le_rfl
      | succ m => exact le_max_right _ _
    have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun m ↦ hM_step m
    have hM_ge_id (m : ℕ) : m ≤ M m := hM_mono.id_le m
    let S : ℕ → Finset ℕ := fun n ↦
      @Finset.filter ℕ (fun m ↦ M m ≤ n) (fun m ↦ Nat.decLe (M m) n) (Finset.range (n + 1))
    let idx : ℕ → ℕ := fun n ↦ if h : (S n).Nonempty then (S n).max' h else 0
    have hidx_tendsto : Tendsto idx atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro k
      refine ⟨M k, fun n hn ↦ ?_⟩
      have hk_mem : k ∈ S n := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨by have := hM_ge_id k; omega, hn⟩
      have hne : (S n).Nonempty := ⟨k, hk_mem⟩
      simpa only [idx, dite_eq_left_of_eq_true (eq_true hne)] using Finset.le_max' (S n) k hk_mem
    have hidx_mem (n : ℕ) (hn : M 0 ≤ n) : M (idx n) ≤ n := by
      have h0_mem : 0 ∈ S n := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hn⟩
      have hne : (S n).Nonempty := ⟨0, h0_mem⟩
      have hmax := Finset.max'_mem (S n) hne
      simp only [S, Finset.mem_filter] at hmax
      simpa only [idx, dite_eq_left_of_eq_true (eq_true hne)] using hmax.2
    let δ : ℕ → ℝ := fun n ↦ 1 / ((idx n : ℝ) + 1)
    have hδ_pos (n : ℕ) : 0 < δ n := by positivity
    have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hidx_tendsto
    have hsvd (n : ℕ) : ∃ (R N : Matrix (Fin (d n)) (Fin (d n)) ℂ),
        Z n = R + N ∧
        R.rank = (Finset.univ.filter fun j : Fin (d n) ↦
          δ n < (Z n).toEuclideanLin.singularValues j).card ∧
        ‖N‖ ≤ δ n := by
      obtain ⟨U, V, hEq⟩ := exists_unitary_mul_diagonal_mul_unitary (Z n)
      let σ : Fin (d n) → ℝ := fun j ↦ (Z n).toEuclideanLin.singularValues j
      let dR : Fin (d n) → ℂ := fun j ↦ if δ n < σ j then (σ j : ℂ) else 0
      let dN : Fin (d n) → ℂ := fun j ↦ if δ n < σ j then 0 else (σ j : ℂ)
      let R : Matrix (Fin (d n)) (Fin (d n)) ℂ :=
        (U : Matrix _ _ ℂ) * diagonal dR * (V : Matrix _ _ ℂ)
      let N : Matrix (Fin (d n)) (Fin (d n)) ℂ :=
        (U : Matrix _ _ ℂ) * diagonal dN * (V : Matrix _ _ ℂ)
      refine ⟨R, N, ?_, ?_, ?_⟩
      · have hdiag : diagonal dR + diagonal dN = diagonal fun j ↦ (σ j : ℂ) := by
          ext i j
          by_cases hij : i = j
          · subst hij; by_cases hlt : δ n < σ i <;> simp [dR, dN, hlt]
          · simp [hij]
        calc Z n = (U : Matrix _ _ ℂ) * diagonal (fun j ↦ (σ j : ℂ)) * (V : Matrix _ _ ℂ) := hEq
          _ = (U : Matrix _ _ ℂ) * (diagonal dR + diagonal dN) * (V : Matrix _ _ ℂ) := by rw [hdiag]
          _ = R + N := by simp only [R, N, Matrix.mul_add, Matrix.add_mul]
      · have hU_det : IsUnit (U : Matrix (Fin (d n)) (Fin (d n)) ℂ).det :=
          UnitaryGroup.det_isUnit U
        have hV_det : IsUnit (V : Matrix (Fin (d n)) (Fin (d n)) ℂ).det :=
          UnitaryGroup.det_isUnit V
        dsimp only [R]
        rw [rank_mul_eq_left_of_isUnit_det _ _ hV_det,
          rank_mul_eq_right_of_isUnit_det _ _ hU_det, rank_diagonal, Fintype.card_subtype]
        refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
        have hδn := hδ_pos n
        by_cases hlt : δ n < σ j
        · have hne : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hδn.trans hlt).ne'
          simp [dR, hlt, hne, σ]
        · simp [dR, hlt, σ]
      · have hnorm : ‖N‖ = ‖diagonal dN‖ := by
          dsimp only [N]
          rw [Matrix.mul_assoc, CStarRing.norm_coe_unitary_mul U,
            CStarRing.norm_mul_coe_unitary _ V]
        rw [hnorm, l2_opNorm_diagonal]
        refine (pi_norm_le_iff_of_nonneg (hδ_pos n).le).mpr fun j ↦ ?_
        by_cases hj : δ n < σ j
        · simp [dN, hj, (hδ_pos n).le]
        · push Not at hj
          simp only [dN, hj.not_gt, ↓reduceIte, Complex.norm_real]
          rw [Real.norm_of_nonneg ((Z n).toEuclideanLin.singularValues_nonneg j)]
          exact hj
    choose R N hEq hR_rank hN_norm using hsvd
    refine ⟨R, N, hEq, ?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ_tendsto
        (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop (M 0)] with n hn
      have hKn : K (idx n) ≤ n := (hM_ge_K (idx n)).trans (hidx_mem n hn)
      have hcard := (hK (idx n) n hKn).2
      rw [hR_rank n]
      exact hcard.le
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ_tendsto
        (Filter.Eventually.of_forall fun n ↦ norm_nonneg _)
        (Filter.Eventually.of_forall hN_norm)
  · rintro ⟨R, N, hEq, hR_lim, hN_lim⟩
    rw [isZeroDistributed_iff_hasSymbolSingularValueDist]
    have h_acs : IsApproxClassOfSeq atTop d (fun _ n ↦ 0) Z := by
      refine ⟨fun m ↦ 1 / ((m : ℝ) + 1), fun m ↦ 1 / ((m : ℝ) + 1),
        tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_one_div_add_atTop_nhds_zero_nat,
        fun m ↦ ?_⟩
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      filter_upwards [hd_pos, hR_lim.eventually (gt_mem_nhds hm_pos),
        hN_lim.eventually (gt_mem_nhds hm_pos)] with n hn hRn hNn
      refine ⟨R n, N n, by rw [zero_add, hEq n], ?_, ?_⟩
      · exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp hRn.le
      · rw [l2_opNorm_toEuclideanCLM]
        exact hNn.le
    have h0_dist : ∀ m : ℕ, HasSymbolSingularValueDist atTop d (fun n ↦ 0)
        (MeasureTheory.symmPiBox 1) 0 := by
      intro _
      rw [← isZeroDistributed_iff_hasSymbolSingularValueDist]
      intro F _ _
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hd_pos] with n hn
      have hdn : (d n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [singularValues_zero_matrix, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hdn, one_mul]
    have : IsFiniteMeasure (volume.restrict (MeasureTheory.symmPiBox 1)) :=
      ⟨by simpa using (MeasureTheory.symmPiBox_pos_ne_top 1).2.lt_top⟩
    exact hasSymbolSingularValueDist_of_isApproxClassOfSeq hd_pos
      (MeasureTheory.symmPiBox_pos_ne_top 1).1 (MeasureTheory.symmPiBox_pos_ne_top 1).2
      aestronglyMeasurable_const (fun _ ↦ aestronglyMeasurable_const)
      (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
        (Filter.Eventually.of_forall fun _ ↦ tendsto_const_nhds))
      h_acs h0_dist

/-- **Schatten-`p` criterion for zero distribution**: if `1 ≤ p` and
`schattenNorm p (Z i) / (d i : ℝ) ^ (1 / p) → 0`, then `{Z i}` is zero-distributed. -/
theorem isZeroDistributed_of_schattenNorm {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    (hd_pos : ∀ᶠ i in l, 0 < d i)
    {Z : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} {p : ℝ} (hp : 1 ≤ p)
    (hlim : Tendsto (fun i ↦ schattenNorm p (Z i) / (d i : ℝ) ^ (1 / p)) l (𝓝 0)) :
    IsZeroDistributed l d Z := by
  have hp_pos : 0 < p := lt_of_lt_of_le one_pos hp
  rw [isZeroDistributed_iff_tendsto_card_singularValues_gt_div hd_pos]
  intro ε hε
  have hrpow : Tendsto (fun i ↦ (schattenNorm p (Z i) / (d i : ℝ) ^ (1 / p)) ^ p / ε ^ p)
      l (𝓝 0) := by
    have h0 : Tendsto (fun i ↦ (schattenNorm p (Z i) / (d i : ℝ) ^ (1 / p)) ^ p) l (𝓝 0) := by
      have hc := (Real.continuous_rpow_const hp_pos.le).continuousAt (x := 0)
      have hcomp : Tendsto ((fun x : ℝ ↦ x ^ p) ∘
          fun i ↦ schattenNorm p (Z i) / (d i : ℝ) ^ (1 / p)) l (𝓝 ((0 : ℝ) ^ p)) :=
        hc.tendsto.comp hlim
      rw [Real.zero_rpow hp_pos.ne'] at hcomp
      exact hcomp
    simpa using h0.div_const (ε ^ p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow
    (Filter.Eventually.of_forall fun i ↦ by positivity) ?_
  filter_upwards [hd_pos] with i hi
  have hdi_pos : (0 : ℝ) < d i := Nat.cast_pos.mpr hi
  have hmarkov :
      ε ^ p * ((Finset.univ.filter fun j : Fin (d i) ↦
          ε < (Z i).toEuclideanLin.singularValues j).card : ℝ) ≤
        schattenNorm p (Z i) ^ p := by
    rw [schattenNorm_def]
    have hsum_nn : 0 ≤ ∑ j : Fin (Fintype.card (Fin (d i))),
        ((Z i).toEuclideanLin.singularValues j) ^ p :=
      Finset.sum_nonneg fun j _ ↦
        Real.rpow_nonneg ((Z i).toEuclideanLin.singularValues_nonneg j) p
    rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hsum_eq : ∑ j : Fin (Fintype.card (Fin (d i))),
          ((Z i).toEuclideanLin.singularValues j) ^ p =
        ∑ j : Fin (d i), ((Z i).toEuclideanLin.singularValues j) ^ p := by
      refine Fintype.sum_equiv (finCongr (Fintype.card_fin (d i))) _ _ fun j ↦ ?_
      simp
    rw [hsum_eq]
    calc ε ^ p * ((Finset.univ.filter fun j : Fin (d i) ↦
            ε < (Z i).toEuclideanLin.singularValues j).card : ℝ)
        = ∑ _j ∈ Finset.univ.filter (fun j : Fin (d i) ↦
            ε < (Z i).toEuclideanLin.singularValues j), ε ^ p := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (d i) ↦
            ε < (Z i).toEuclideanLin.singularValues j),
            ((Z i).toEuclideanLin.singularValues j) ^ p := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact Real.rpow_le_rpow hε.le (Finset.mem_filter.mp hj).2.le hp_pos.le
      _ ≤ ∑ j : Fin (d i), ((Z i).toEuclideanLin.singularValues j) ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
            Real.rpow_nonneg ((Z i).toEuclideanLin.singularValues_nonneg j) p
  have hdenom : ((d i : ℝ) ^ (1 / p)) ^ p = (d i : ℝ) := by
    rw [← Real.rpow_mul hdi_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  rw [Real.div_rpow (schattenNorm_nonneg p (Z i)) (Real.rpow_nonneg hdi_pos.le _), hdenom,
    div_div, div_le_div_iff₀ hdi_pos (by positivity)]
  calc ((Finset.univ.filter fun j : Fin (d i) ↦
          ε < (Z i).toEuclideanLin.singularValues j).card : ℝ) * ((d i : ℝ) * ε ^ p)
      = (d i : ℝ) * (ε ^ p * ((Finset.univ.filter fun j : Fin (d i) ↦
          ε < (Z i).toEuclideanLin.singularValues j).card : ℝ)) := by ring
    _ ≤ (d i : ℝ) * schattenNorm p (Z i) ^ p := by gcongr
    _ = schattenNorm p (Z i) ^ p * (d i : ℝ) := by ring

/-- **Spectral-norm (`p = ∞`) criterion for zero distribution**: if `‖Z i‖ → 0` in the Euclidean
operator norm, then `{Z i}` is zero-distributed. -/
theorem isZeroDistributed_of_l2_opNorm {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    (hd_pos : ∀ᶠ i in l, 0 < d i)
    {Z : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hlim : Tendsto (fun i ↦ ‖Z i‖) l (𝓝 0)) :
    IsZeroDistributed l d Z := by
  rw [isZeroDistributed_iff_tendsto_card_singularValues_gt_div hd_pos]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hd_pos, hlim.eventually (gt_mem_nhds hε)] with i hi hnorm
  have hempty : (Finset.univ.filter fun j : Fin (d i) ↦
      ε < (Z i).toEuclideanLin.singularValues j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _
    push Not
    have hle : (Z i).toEuclideanLin.singularValues j ≤ ‖Z i‖ := by
      have h0 : ‖Z i‖ = (Z i).toEuclideanLin.singularValues 0 := by
        rw [← l2_opNorm_toEuclideanCLM,
          ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
        rfl
      rw [h0]
      exact (Z i).toEuclideanLin.singularValues_antitone (Nat.zero_le _)
    exact hle.trans hnorm.le
  simp [hempty]

end ZeroDistributed

end Matrix
