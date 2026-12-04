module

public import PaperLib.Statistics.HighDimensional.PhaseRetrievalLandscape
public import PaperLib.Statistics.HighDimensional.WirtingerLocalRegularity

import PaperLib.Optimization.FirstOrder.SpectralInitialization
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Global Benign Second-Order Landscape for Complex Quartic Phase Retrieval

Combines `PaperLib.Optimization.benign_landscape_outside_local_ball` (global elimination of
spurious second-order stationary points outside `phaseDist x x_s ≤ 1 / 8`),
`PaperLib.Optimization.wirtinger_local_curvature_unit` (co-coercive local curvature inside
`phaseDist x x_s ≤ 1 / 8`), `Optimization.phaseQuarticLoss_benign_landscape_fin_one` (`n = 1`),
and `Optimization.phaseQuarticLoss_critical_of_zero_signal` (`x_s = 0`) to prove the complete
Sun–Qu–Wright (2018, Theorem 2.1) global benign second-order landscape theorem unconditionally
under standard Lean axioms.

## Main results

* `PaperLib.Optimization.benign_landscape_theorem`: complete Sun–Qu–Wright (2018, Theorem 2.1)
  global benign second-order landscape for all `n, m ≥ 1` with `C n (log n)³ ≤ m` and all
  `x_s ∈ ℂⁿ`.

## References

* Ju Sun, Qing Qu, and John Wright, *A geometric analysis of phase retrieval*, Found. Comput.
  Math. 18 (2018), no. 5, 1131–1198.
-/

public section

noncomputable section

open MeasureTheory Optimization ProbabilityTheory Filter TauCeti.Probability
open scoped Real InnerProductSpace BigOperators

namespace PaperLib.Optimization

private lemma real_smul_euclidean_bpl {ι : Type*} (r : ℝ) (x : EuclideanSpace ℂ ι) :
    r • x = (r : ℂ) • x := by ext i; simp [Complex.real_smul]

private lemma half_lt_log_bpl {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) < Real.log n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  exact ((Real.lt_log_iff_exp_lt zero_lt_two).mpr h1).trans_le (Real.log_le_log zero_lt_two hn2)

private lemma exp_neg_mul_le_div_bpl {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-c * (m : ℝ)) ≤ 1 / (c * (m : ℝ)) := by
  have hcm : 0 < c * (m : ℝ) := mul_pos hc (Nat.cast_pos.mpr hm)
  rw [neg_mul, Real.exp_neg, one_div]
  exact inv_anti₀ hcm (by linarith [Real.add_one_le_exp (c * (m : ℝ))])

private lemma measureReal_compl_le_of_isClosed_bpl {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [BorelSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {E : Set α} (hE : IsClosed E) {p : ℝ} (hP : 1 - p ≤ P.real E) : P.real Eᶜ ≤ p := by
  rw [probReal_compl_eq_one_sub hE.measurableSet]; linarith

/-- Complete Sun–Qu–Wright (2018, Theorem 2.1) global benign second-order landscape for complex
quartic phase retrieval: for all `n, m ≥ 1` with `C n (log n)³ ≤ m` and every `x_s ∈ ℂⁿ`, with
probability at least `1 - C_prob / m`, the measurement vectors span `ℂⁿ` and every second-order
stationary point recovers `x_s` up to global phase (`phaseDist x x_s = 0`). -/
theorem benign_landscape_theorem :
    ∃ C > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → C * (n : ℝ) * (Real.log n) ^ 3 ≤ (m : ℝ) →
        ∀ x_s : EuclideanSpace ℂ (Fin n),
          1 - C_prob / (m : ℝ) ≤
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ |
                let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
                let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
                Submodule.span ℂ (Set.range v) = ⊤ ∧
                  ∀ x : EuclideanSpace ℂ (Fin n),
                    fderiv ℝ (phaseQuarticLoss v b) x = 0 →
                    (∀ h : EuclideanSpace ℂ (Fin n),
                      0 ≤ secondDeriv (phaseQuarticLoss v b) x h) →
                    phaseDist x x_s = 0} := by
  classical
  obtain ⟨C₁, hC₁, Cp₁, hCp₁, hout⟩ := benign_landscape_outside_local_ball
  obtain ⟨C₂, hC₂, Cp₂, hCp₂, hloc⟩ := wirtinger_local_curvature_unit
  obtain ⟨C₃, hC₃, c₃, hc₃, hcov⟩ := sample_covariance_concentration
  let C : ℝ := max (max C₁ (4 * C₂)) (8 * C₃)
  let Cp : ℝ := max (Cp₁ + Cp₂) (2 / c₃)
  refine ⟨C, by positivity, Cp, by positivity, fun {n m} hn hm hCm x_s ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [phaseQuarticLoss_benign_landscape_fin_one hm x_s]
    linarith [div_nonneg (by positivity : (0 : ℝ) ≤ Cp) (Nat.cast_nonneg (α := ℝ) m)]
  · let P := Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlogn := half_lt_log_bpl hn2
    have hlogn3 : (1 / 8 : ℝ) < (Real.log n) ^ 3 := by
      nlinarith only [hlogn, sq_nonneg (Real.log n)]
    have hmono {D : ℝ} (hD : D ≤ C) : D * (n : ℝ) * (Real.log n) ^ 3 ≤ (m : ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _))
        (by linarith only [hlogn3])).trans hCm
    by_cases hxs : x_s = 0
    · subst hxs
      have hC₃m : C₃ * (n : ℝ) ≤ (m : ℝ) := by
        have h1 := hmono (le_max_right _ _)
        nlinarith only [h1, hlogn3, hC₃, Nat.cast_nonneg (α := ℝ) n]
      have hsub : 1 - Cp / (m : ℝ) ≤ 1 - 2 * Real.exp (-c₃ * (m : ℝ)) := by
        have h1 := exp_neg_mul_le_div_bpl hc₃ hm
        have h2 : (2 / c₃) / (m : ℝ) ≤ Cp / (m : ℝ) :=
          div_le_div_of_nonneg_right (le_max_right _ _) hm_pos.le
        nlinarith only [h1, h2, show 2 * (1 / (c₃ * (m : ℝ))) = (2 / c₃) / (m : ℝ) by ring]
      refine (hsub.trans (hcov hn hm hC₃m)).trans
        (measureReal_mono (fun w hw ↦ ⟨hw.2, fun x hfd _ ↦ ?_⟩) (measure_ne_top P _))
      have hb0 :
          (fun k : Fin m ↦ ‖⟪WithLp.toLp 2 (w k), (0 : EuclideanSpace ℂ (Fin n))⟫_ℂ‖) = 0 := by
        ext k; simp
      rw [hb0] at hfd
      rw [(phaseQuarticLoss_critical_of_zero_signal hm hw.2 x).mp hfd, phaseDist_self]
    · let R : ℝ := ‖x_s‖
      have hR : 0 < R := norm_pos_iff.mpr hxs
      let u_s : EuclideanSpace ℂ (Fin n) := (R⁻¹ : ℝ) • x_s
      have hu_s : ‖u_s‖ = 1 := by
        dsimp only [u_s]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), show ‖x_s‖ = R from rfl,
          inv_mul_cancel₀ hR.ne']
      have hxs_eq : x_s = R • u_s := by simp [u_s, smul_smul, mul_inv_cancel₀ hR.ne']
      have hC₂m : C₂ * (n : ℝ) * Real.log n ≤ (m : ℝ) := by
        have h1 := hmono ((le_max_right _ _).trans (le_max_left _ _))
        have hsq : (1 / 4 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith only [hlogn]
        have h2 : Real.log n ≤ 4 * (Real.log n) ^ 3 := by
          have := mul_le_mul_of_nonneg_right hsq (by linarith only [hlogn] : 0 ≤ Real.log n)
          linarith only [this]
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₂.le (Nat.cast_nonneg (α := ℝ) n))
        linarith only [h1, h3]
      have hPout := hout hn2 hm (hmono ((le_max_left _ _).trans (le_max_left _ _))) hu_s
      have hPloc := hloc hn2 hm hC₂m hu_s
      set E_out := {w : Fin m → Fin n → ℂ |
        let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
        let b : Fin m → ℝ := fun k ↦ ‖⟪v k, u_s⟫_ℂ‖
        Submodule.span ℂ (Set.range v) = ⊤ ∧ ∀ x : EuclideanSpace ℂ (Fin n),
          fderiv ℝ (phaseQuarticLoss v b) x = 0 →
          (∀ h : EuclideanSpace ℂ (Fin n), 0 ≤ secondDeriv (phaseQuarticLoss v b) x h) →
          phaseDist x u_s ≤ 1 / 8}
      set E_loc := {w : Fin m → Fin n → ℂ |
        let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
        let b : Fin m → ℝ := fun k ↦ ‖⟪v k, u_s⟫_ℂ‖
        ∀ x : EuclideanSpace ℂ (Fin n), phaseDist x u_s ≤ 1 / 8 →
          ∀ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • u_s‖ = phaseDist x u_s →
            (1 / 4 : ℝ) * phaseDist x u_s ^ 2 + (1 / 10 : ℝ) *
                ((1 / (m : ℝ)) * ∑ k : Fin m,
                  ‖⟪v k, x - Complex.exp ((φ : ℂ) * Complex.I) • u_s⟫_ℂ‖ ^ 4) ≤
              (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • u_s, phaseQuarticGrad v b x⟫_ℂ).re}
      have hEloc_cl : IsClosed E_loc := by
        have hg (x : EuclideanSpace ℂ (Fin n)) : Continuous fun w : Fin m → Fin n → ℂ ↦
            phaseQuarticGrad (fun k ↦ WithLp.toLp 2 (w k))
              (fun k ↦ ‖⟪WithLp.toLp 2 (w k), u_s⟫_ℂ‖) x := by
          simp only [phaseQuarticGrad_def]; fun_prop
        have hpt (x : EuclideanSpace ℂ (Fin n)) (φ : ℝ) : IsClosed {w : Fin m → Fin n → ℂ |
            (1 / 4 : ℝ) * phaseDist x u_s ^ 2 + (1 / 10 : ℝ) *
                ((1 / (m : ℝ)) * ∑ k : Fin m,
                  ‖⟪WithLp.toLp 2 (w k), x - Complex.exp ((φ : ℂ) * Complex.I) • u_s⟫_ℂ‖ ^ 4) ≤
              (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • u_s,
                phaseQuarticGrad (fun k ↦ WithLp.toLp 2 (w k))
                  (fun k ↦ ‖⟪WithLp.toLp 2 (w k), u_s⟫_ℂ‖) x⟫_ℂ).re} :=
          isClosed_le (by fun_prop) (Complex.continuous_re.comp (continuous_const.inner (hg x)))
        convert isClosed_iInter fun x : EuclideanSpace ℂ (Fin n) ↦
          isClosed_iInter fun _ : phaseDist x u_s ≤ 1 / 8 ↦
            isClosed_iInter fun φ : ℝ ↦
              isClosed_iInter fun _ : ‖x - Complex.exp ((φ : ℂ) * Complex.I) • u_s‖ =
                phaseDist x u_s ↦ hpt x φ using 1
        ext w; simp only [E_loc, Set.mem_iInter, Set.mem_ofPred_eq]
      have hcompl : P.real E_locᶜ ≤ Cp₂ / (m : ℝ) :=
        (measureReal_compl_le_of_isClosed_bpl P hEloc_cl hPloc).trans
          (div_le_div_of_nonneg_left hCp₂.le hm_pos
            (by nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]))
      have hinter : 1 - Cp / (m : ℝ) ≤ P.real (E_out ∩ E_loc) := by
        have hsub : E_out ⊆ (E_out ∩ E_loc) ∪ E_locᶜ := fun w hw ↦
          if h : w ∈ E_loc then Or.inl ⟨hw, h⟩ else Or.inr h
        have h1 := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
        have h2 : (Cp₁ + Cp₂) / (m : ℝ) ≤ Cp / (m : ℝ) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hm_pos.le
        rw [add_div] at h2; linarith only [h1, hPout, hcompl, h2]
      refine hinter.trans (measureReal_mono (fun w ⟨hw_out, hw_loc⟩ ↦
        ⟨hw_out.1, fun x hfd hsd ↦ ?_⟩) (measure_ne_top P _))
      let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
      let b_u : Fin m → ℝ := fun k ↦ ‖⟪v k, u_s⟫_ℂ‖
      let x' : EuclideanSpace ℂ (Fin n) := (R⁻¹ : ℝ) • x
      have hx_eq : x = R • x' := by simp [x', smul_smul, mul_inv_cancel₀ hR.ne']
      have hb_eq (k : Fin m) : ‖⟪v k, x_s⟫_ℂ‖ = R * b_u k := by
        dsimp only [b_u]
        rw [hxs_eq, real_smul_euclidean_bpl R u_s, inner_smul_right, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hR.le]
      have hgrad0 : phaseQuarticGrad v b_u x' = 0 := by
        have hsc : phaseQuarticGrad v (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖) x =
            (R ^ 3) • phaseQuarticGrad v b_u x' := by
          rw [phaseQuarticGrad_def, phaseQuarticGrad_def, Finset.smul_sum, Finset.smul_sum,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hx_eq, hb_eq k, real_smul_euclidean_bpl R x', inner_smul_right, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow, mul_pow, ← mul_sub,
            real_smul_euclidean_bpl (1 / (m : ℝ)), real_smul_euclidean_bpl (R ^ 3),
            real_smul_euclidean_bpl (1 / (m : ℝ)), real_smul_euclidean_bpl,
            real_smul_euclidean_bpl]
          simp only [smul_smul]; congr 1; push_cast; ring
        have h0 : phaseQuarticGrad v (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖) x = 0 := by
          have h := congrArg (fun L ↦ L (phaseQuarticGrad v (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖) x)) hfd
          rw [fderiv_phaseQuarticLoss_apply, zero_apply,
            inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
            Complex.ofReal_re] at h
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [h]))
        rw [h0] at hsc; exact (smul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero 3 hR.ne')
      have hfd' : fderiv ℝ (phaseQuarticLoss v b_u) x' = 0 := by
        ext h; simp [fderiv_phaseQuarticLoss_apply, hgrad0]
      have hsd' : ∀ h : EuclideanSpace ℂ (Fin n),
          0 ≤ secondDeriv (phaseQuarticLoss v b_u) x' h := by
        intro h; have h2 := hsd h
        have hsc : secondDeriv (phaseQuarticLoss v (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖)) x h =
            R ^ 2 * secondDeriv (phaseQuarticLoss v b_u) x' h := by
          rw [secondDeriv_phaseQuarticLoss, secondDeriv_phaseQuarticLoss, Finset.mul_sum,
            Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hx_eq, hb_eq k, real_smul_euclidean_bpl R x', inner_smul_right, star_mul,
            Complex.star_def, Complex.conj_ofReal, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hR.le, mul_pow, mul_pow]
          simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hsc] at h2; exact nonneg_of_mul_nonneg_right h2 (sq_pos_of_pos hR)
      have hle : phaseDist x' u_s ≤ 1 / 8 := hw_out.2 x' hfd' hsd'
      obtain ⟨φ, hφ⟩ := exists_phase_norm_sub_eq_phaseDist x' u_s
      have hcurv := hw_loc x' hle φ hφ
      rw [hgrad0, inner_zero_right, Complex.zero_re] at hcurv
      have hnn : 0 ≤ (1 / 10 : ℝ) * ((1 / (m : ℝ)) *
          ∑ k : Fin m, ‖⟪v k, x' - Complex.exp ((φ : ℂ) * Complex.I) • u_s⟫_ℂ‖ ^ 4) :=
        mul_nonneg (by norm_num) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4))
      have hd0 : phaseDist x' u_s = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith only [hcurv, hnn]) (sq_nonneg _))
      obtain ⟨ψ, hψ⟩ := (phaseDist_eq_zero_iff x' u_s).mp hd0
      exact (phaseDist_eq_zero_iff x x_s).mpr ⟨ψ, by rw [hx_eq, hψ, hxs_eq, smul_comm]⟩

end PaperLib.Optimization

end
