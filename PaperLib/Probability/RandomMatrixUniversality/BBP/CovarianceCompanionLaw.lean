module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceLocalLaw
public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceDomainClosure
public import PaperLib.Probability.RandomMatrixUniversality.BBP.MarchenkoPasturStieltjes

/-!
# Companion Block Local Law and Column-Deletion Infrastructure

Under standard Lean axioms, companion `(Sum.inr μ, Sum.inr ν)` local law and column-deletion
resolvent perturbation
infrastructure supporting the all-four-block linearized resolvent local law
(`CovarianceBlockLaw.lean`):

* Exact duality `mpStieltjesScaled 1 γ⁻¹ (w / γ) = γ * mpCompanionStieltjesScaled 1 γ w`.
* High-probability `(Sum.inr μ, Sum.inr ν)` local law on product entry measures via the scaled
  Hermitian transpose `√(n / p) • Xᴴ`.
* Quantitative `O(n⁻¹/²)` Stieltjes perturbation bound for deleting one column (`n ↦ n - 1`).
* Exact product-measure factorization and resolvent identity for column insertion
  `(v, Y) ↦ insertCol hn μ₀ c v Y`.

## Main Declarations

* `ProbabilityTheory.mpStieltjesScaled_inv_gamma`
* `ProbabilityTheory.eq_pi_entryRowMeasure_of_map_uncurry`
* `ProbabilityTheory.measurableSet_localLaw_event`
* `ProbabilityTheory.product_entry_linearizedResolvent_inr_inr_law`
* `ProbabilityTheory.norm_colDrop_mpStieltjesScaled_sub_le`
* `ProbabilityTheory.colInsertEquiv`, `ProbabilityTheory.insertCol`
* `ProbabilityTheory.sampleCovResolvent_zeroCol_insertCol`, `ProbabilityTheory.map_insertCol_prod`
-/

public section
noncomputable section

open Complex Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

section CompanionBlockLaw

/-- Exact duality between the Marchenko--Pastur Stieltjes transform at `(γ⁻¹, w / γ)` and the
companion Stieltjes transform at `(γ, w)`:
`mpStieltjesScaled 1 γ⁻¹ (w / γ) = γ * mpCompanionStieltjesScaled 1 γ w`. -/
theorem mpStieltjesScaled_inv_gamma {γ : ℝ} (hγ : 0 < γ) {w : ℂ} (hw : 0 < w.im) :
    mpStieltjesScaled 1 γ⁻¹ (w / (γ : ℂ)) = (γ : ℂ) * mpCompanionStieltjesScaled 1 γ w := by
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
  set w' : ℂ := w / (γ : ℂ)
  have hw'_im : 0 < w'.im := by
    dsimp only [w']
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.mpr hγ) hw
  have hw'_ne : w' ≠ 0 := fun h ↦ by simp [h] at hw'_im
  set z : ℂ := (γ : ℂ) * mpCompanionStieltjesScaled 1 γ w
  set m' : ℂ := mpStieltjesScaled 1 γ⁻¹ w'
  have hquad_m := mpStieltjesScaled_quad_eq zero_lt_one hγ.le hw
  have hquad_z : ((1 ^ 2 * γ⁻¹ : ℝ) : ℂ) * w' * z ^ 2 +
      (w' + ((1 ^ 2 * (γ⁻¹ - 1) : ℝ) : ℂ)) * z + 1 = 0 := by
    dsimp only [z, w']
    rw [mpCompanionStieltjesScaled_def]
    push_cast at hquad_m ⊢
    simp only [one_pow, one_mul] at hquad_m ⊢
    have h1 : (γ : ℂ)⁻¹ * (w / (γ : ℂ)) *
        ((γ : ℂ) * ((γ : ℂ) * mpStieltjesScaled 1 γ w - (1 - (γ : ℂ)) * w⁻¹)) ^ 2 +
        (w / (γ : ℂ) + ((γ : ℂ)⁻¹ - 1)) *
        ((γ : ℂ) * ((γ : ℂ) * mpStieltjesScaled 1 γ w - (1 - (γ : ℂ)) * w⁻¹)) + 1 =
        (γ : ℂ) * ((γ : ℂ) * w * mpStieltjesScaled 1 γ w ^ 2 +
          (w + ((γ : ℂ) - 1)) * mpStieltjesScaled 1 γ w + 1) := by
      field_simp [hγC, hw_ne]; ring
    rw [h1, hquad_m, mul_zero]
  have hfac := mp_scaled_residual_factor zero_lt_one (inv_nonneg.mpr hγ.le) hw'_im z
  have hfac0 : w' * (z - m') *
      (mpStabilityDenom 1 γ⁻¹ w' + ((1 ^ 2 * γ⁻¹ : ℝ) : ℂ) * (w' * (z - m'))) = 0 := by
    calc w' * (z - m') * (mpStabilityDenom 1 γ⁻¹ w' + ((1 ^ 2 * γ⁻¹ : ℝ) : ℂ) * (w' * (z - m')))
        = w' * (((1 ^ 2 * γ⁻¹ : ℝ) : ℂ) * w' * z ^ 2 +
            (w' + ((1 ^ 2 * (γ⁻¹ - 1) : ℝ) : ℂ)) * z + 1) := hfac.symm
      _ = w' * 0 := by rw [hquad_z]
      _ = 0 := mul_zero _
  have hsec_im : 0 < (mpStabilityDenom 1 γ⁻¹ w' +
      ((1 ^ 2 * γ⁻¹ : ℝ) : ℂ) * (w' * (z - m'))).im := by
    have hrew : mpStabilityDenom 1 γ⁻¹ w' + ((1 ^ 2 * γ⁻¹ : ℝ) : ℂ) * (w' * (z - m')) =
        ((γ⁻¹ : ℝ) : ℂ) * (1 + w' * m') + (1 + w * mpStieltjesScaled 1 γ w) +
          (w' - ((1 + γ⁻¹ : ℝ) : ℂ)) := by
      rw [mpStabilityDenom_def]
      dsimp only [z, w', m']
      rw [mpCompanionStieltjesScaled_def]
      push_cast
      field_simp [hγC, hw_ne]; ring
    rw [hrew]
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.one_im, zero_add,
      sub_zero, Complex.im_ofReal_mul]
    have h1 := im_one_add_mul_mpStieltjesScaled_pos zero_lt_one (inv_nonneg.mpr hγ.le) hw'_im
    have h2 := im_one_add_mul_mpStieltjesScaled_pos zero_lt_one hγ.le hw
    simp only [Complex.add_im, Complex.one_im, zero_add] at h1 h2
    have h3 : 0 < γ⁻¹ * (w' * m').im := mul_pos (inv_pos.mpr hγ) h1
    linarith
  have hsec_ne : mpStabilityDenom 1 γ⁻¹ w' +
      ((1 ^ 2 * γ⁻¹ : ℝ) : ℂ) * (w' * (z - m')) ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_im] at hsec_im; exact lt_irrefl 0 hsec_im
  rcases mul_eq_zero.mp hfac0 with h0 | h0
  · rcases mul_eq_zero.mp h0 with hw0 | hzm
    · exact absurd hw0 hw'_ne
    · exact (sub_eq_zero.mp hzm).symm
  · exact absurd h0 hsec_ne

/-- `τ⁻¹ ≤ mpMaxNorm γMax τ` whenever `0 < τ`. -/
theorem inv_le_mpMaxNorm_self {γMax τ : ℝ} (hτ : 0 < τ) :
    τ⁻¹ ≤ mpMaxNorm γMax τ := by
  rw [mpMaxNorm_def, mpTopIm_def]
  linarith [le_max_left τ⁻¹ (16 * (1 + γMax + τ⁻¹)), inv_pos.mpr hτ]

/-- Continuity of finite sums of continuous complex-valued functions. -/
theorem continuous_finset_sum_complex {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Comparison of control parameters under transpose rescaling `(γ, n, w) ↦ (γ⁻¹, p, w / γ)`. -/
private lemma mpControl_inv_gamma_le {γMin γMax τ : ℝ} (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hγ_lo : γMin ≤ (p : ℝ) / n) (hγ_hi : (p : ℝ) / n ≤ γMax)
    {w : ℂ} (hw : w ∈ mpSpectralDomain n τ) :
    let γ : ℝ := (p : ℝ) / n
    let c_m := mpMinStieltjes γMax τ
    mpControl 1 γ⁻¹ p (w / (γ : ℂ)) ≤
      (γMax + Real.sqrt γMax / (τ * c_m) + 1) * mpControl 1 γ n w := by
  intro γ c_m
  rw [mpSpectralDomain_def] at hw
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  have hγ_pos : 0 < γ := hγMin.trans_le hγ_lo
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hw_im : 0 < w.im := hw.1
  have hc_m_pos : 0 < c_m := mpMinStieltjes_pos hγMax hτ.1
  have him_div : (w / (γ : ℂ)).im = w.im / γ := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul, div_eq_inv_mul]
  have hp_im : (p : ℝ) * (w / (γ : ℂ)).im = (n : ℝ) * w.im := by
    rw [him_div]; dsimp only [γ]; field_simp [hn_pos.ne', hp_pos.ne']
  have him_m' : (mpStieltjesScaled 1 γ⁻¹ (w / (γ : ℂ))).im ≤
      γMax ^ 2 * (mpStieltjesScaled 1 γ w).im + γMax * (w.im / τ ^ 2) := by
    rw [mpStieltjesScaled_inv_gamma hγ_pos hw_im, mpCompanionStieltjesScaled_def]
    have hinv_im : (w⁻¹).im = -w.im / ‖w‖ ^ 2 := by
      rw [Complex.inv_im, Complex.normSq_eq_norm_sq, neg_div]
    have hrew : ((γ : ℂ) * ((γ : ℂ) * mpStieltjesScaled 1 γ w - (1 - (γ : ℂ)) * w⁻¹)).im =
        γ ^ 2 * (mpStieltjesScaled 1 γ w).im + γ * (1 - γ) * (w.im / ‖w‖ ^ 2) := by
      rw [mul_sub, Complex.sub_im, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
        show (γ : ℂ) * (1 - (γ : ℂ)) = ((γ * (1 - γ) : ℝ) : ℂ) by push_cast; ring,
        Complex.im_ofReal_mul, Complex.im_ofReal_mul, hinv_im]
      ring
    rw [hrew]
    have hm_im_nn : 0 ≤ (mpStieltjesScaled 1 γ w).im :=
      (im_mpStieltjesScaled_pos zero_lt_one hw_im).le
    have h1 : γ ^ 2 * (mpStieltjesScaled 1 γ w).im ≤ γMax ^ 2 * (mpStieltjesScaled 1 γ w).im :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ_pos.le hγ_hi 2) hm_im_nn
    have h2 : γ * (1 - γ) * (w.im / ‖w‖ ^ 2) ≤ γMax * (w.im / τ ^ 2) := by
      have h1m : γ * (1 - γ) ≤ γMax := by nlinarith [sq_nonneg γ]
      have hdiv : w.im / ‖w‖ ^ 2 ≤ w.im / τ ^ 2 :=
        div_le_div_of_nonneg_left hw_im.le (sq_pos_of_pos hτ.1)
          (pow_le_pow_left₀ hτ.1.le hw.2.1 2)
      by_cases h1γ : 0 ≤ 1 - γ
      · exact mul_le_mul h1m hdiv (by positivity) hγMax.le
      · have hneg : γ * (1 - γ) * (w.im / ‖w‖ ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγ_pos.le (by linarith))
            (by positivity)
        exact hneg.trans (by positivity)
    linarith
  have hdom := mpDomainBounds hγMin hγ_lo hγ_hi hτ hn hw_im hw.2.1
    (hw.2.2.1.trans (inv_le_mpMaxNorm_self hτ.1))
  have hΨ_lb_n : c_m / Real.sqrt n ≤ mpControl 1 γ n w := hdom.2.2.2.2.2.1
  have hΨ_lb_inv : ((n : ℝ) * w.im)⁻¹ ≤ mpControl 1 γ n w := hdom.2.2.2.2.2.2.1
  have hΨ_lb_sqrt : Real.sqrt ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) ≤
      mpControl 1 γ n w := by
    rw [mpControl_def]; linarith [inv_nonneg.mpr (mul_pos hn_pos hw_im).le]
  have hsqrt_le : Real.sqrt ((mpStieltjesScaled 1 γ⁻¹ (w / (γ : ℂ))).im / ((n : ℝ) * w.im)) ≤
      (γMax + Real.sqrt γMax / (τ * c_m)) * mpControl 1 γ n w := by
    have hdiv : (mpStieltjesScaled 1 γ⁻¹ (w / (γ : ℂ))).im / ((n : ℝ) * w.im) ≤
        γMax ^ 2 * ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) +
          γMax / (τ ^ 2 * n) := by
      have hstep := div_le_div_of_nonneg_right him_m' (mul_pos hn_pos hw_im).le
      refine hstep.trans_eq ?_
      field_simp [hn_pos.ne', hw_im.ne', hτ.1.ne']
    have hsqrt_add : Real.sqrt (γMax ^ 2 * ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) +
        γMax / (τ ^ 2 * n)) ≤
        Real.sqrt (γMax ^ 2 * ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im))) +
        Real.sqrt (γMax / (τ ^ 2 * n)) := by
      have ha : 0 ≤ γMax ^ 2 * ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) :=
        mul_nonneg (sq_nonneg _)
          (div_nonneg (im_mpStieltjesScaled_pos zero_lt_one hw_im).le (mul_pos hn_pos hw_im).le)
      have hb : 0 ≤ γMax / (τ ^ 2 * n) :=
        div_nonneg hγMax.le (mul_pos (sq_pos_of_pos hτ.1) hn_pos).le
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
        mul_nonneg (Real.sqrt_nonneg (γMax ^ 2 * ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im))))
          (Real.sqrt_nonneg (γMax / (τ ^ 2 * n)))]
    calc Real.sqrt ((mpStieltjesScaled 1 γ⁻¹ (w / (γ : ℂ))).im / ((n : ℝ) * w.im))
        ≤ Real.sqrt (γMax ^ 2 * ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) +
            γMax / (τ ^ 2 * n)) := Real.sqrt_le_sqrt hdiv
      _ ≤ Real.sqrt (γMax ^ 2 * ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im))) +
            Real.sqrt (γMax / (τ ^ 2 * n)) := hsqrt_add
      _ = γMax * Real.sqrt ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) +
            (Real.sqrt γMax / (τ * c_m)) * (c_m / Real.sqrt n) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hγMax.le,
            Real.sqrt_div hγMax.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ.1.le]
          field_simp [hτ.1.ne', hc_m_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      _ ≤ γMax * mpControl 1 γ n w + (Real.sqrt γMax / (τ * c_m)) * mpControl 1 γ n w :=
          add_le_add (mul_le_mul_of_nonneg_left hΨ_lb_sqrt hγMax.le)
            (mul_le_mul_of_nonneg_left hΨ_lb_n (div_nonneg (Real.sqrt_nonneg _)
              (mul_pos hτ.1 hc_m_pos).le))
      _ = (γMax + Real.sqrt γMax / (τ * c_m)) * mpControl 1 γ n w := by ring
  rw [mpControl_def, hp_im]
  linarith [hsqrt_le, hΨ_lb_inv]

/-- Spectral domain inclusion under transpose rescaling `w ↦ w / γ`. -/
private lemma div_gamma_mem_mpSpectralDomain {γMin γMax τ : ℝ} (hγMin : 0 < γMin)
    (hγ_le : γMin ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    let τ' : ℝ := min (τ / 2) (min (τ / (2 * max 1 γMax)) (τ * γMin / 2))
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ τ' ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ (n p : ℕ), N₁ ≤ n → 1 ≤ p → γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
        ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
          w / (((p : ℝ) / n : ℝ) : ℂ) ∈ mpSpectralDomain p τ' := by
  intro τ'
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  have hτ'_pos : 0 < τ' := lt_min (by linarith [hτ.1])
    (lt_min (div_pos hτ.1 (mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_left _ _))))
      (div_pos (mul_pos hτ.1 hγMin) two_pos))
  have hτ'_lt1 : τ' < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hτ.2])
  have hτ'_le_half : τ' ≤ τ / 2 := min_le_left _ _
  have hτ'_le_max : τ' ≤ τ / (2 * max 1 γMax) := (min_le_right _ _).trans (min_le_left _ _)
  have hτ'_le_min : τ' ≤ τ * γMin / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N_a, hN_a, hNa⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := γMax ^ τ') (α := τ / 2) (by linarith [hτ.1])
  refine ⟨N_a, hN_a, ⟨hτ'_pos, hτ'_lt1⟩, fun n p hn hp hγ_lo hγ_hi w hw ↦ ?_⟩
  rw [mpSpectralDomain_def] at hw ⊢
  set γ : ℝ := (p : ℝ) / n
  have hn1 : 1 ≤ n := le_trans hN_a hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hγ_pos : 0 < γ := hγMin.trans_le hγ_lo
  have him_eq : (w / (γ : ℂ)).im = w.im / γ := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul, div_eq_inv_mul]
  have hnorm_eq : ‖w / (γ : ℂ)‖ = ‖w‖ / γ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le]
  have hinv_le : (τ * γMin)⁻¹ ≤ τ'⁻¹ :=
    inv_anti₀ hτ'_pos (hτ'_le_min.trans (by linarith [mul_pos hτ.1 hγMin]))
  refine ⟨by rw [him_eq]; exact div_pos hw.1 hγ_pos, ?_, ?_, ?_, ?_⟩
  · rw [hnorm_eq]
    calc τ' ≤ τ / (2 * max 1 γMax) := hτ'_le_max
      _ ≤ τ / γMax := div_le_div_of_nonneg_left hτ.1.le hγMax
            (by linarith [le_max_right (1 : ℝ) γMax])
      _ ≤ ‖w‖ / γ := div_le_div₀ (norm_nonneg w) hw.2.1 hγ_pos hγ_hi
  · rw [hnorm_eq]
    calc ‖w‖ / γ ≤ τ⁻¹ / γMin := div_le_div₀ (inv_nonneg.mpr hτ.1.le) hw.2.2.1 hγMin hγ_lo
      _ = (τ * γMin)⁻¹ := by rw [div_eq_mul_inv, mul_inv]
      _ ≤ τ'⁻¹ := hinv_le
  · rw [him_eq, le_div_iff₀ hγ_pos]
    have hp_eq : (p : ℝ) = γ * n := by dsimp only [γ]; field_simp [hn_pos.ne']
    rw [hp_eq, Real.mul_rpow hγ_pos.le hn_pos.le]
    have hγ_mul : γ ^ (-(1 : ℝ) + τ') * γ = γ ^ τ' := by
      rw [← Real.rpow_add_one hγ_pos.ne']; congr 1; ring
    have hγ_le_pow : γ ^ τ' ≤ γMax ^ τ' := Real.rpow_le_rpow hγ_pos.le hγ_hi hτ'_pos.le
    have hna := hNa n hn
    calc γ ^ (-(1 : ℝ) + τ') * (n : ℝ) ^ (-(1 : ℝ) + τ') * γ
        = γ ^ τ' * (n : ℝ) ^ (-(1 : ℝ) + τ') := by rw [mul_right_comm, hγ_mul]
      _ ≤ γMax ^ τ' * (n : ℝ) ^ (-(1 : ℝ) + τ / 2) :=
          mul_le_mul hγ_le_pow (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
            (Real.rpow_nonneg hn_pos.le _) (by positivity)
      _ = (γMax ^ τ' * (n : ℝ) ^ (-(τ / 2))) * (n : ℝ) ^ (-(1 : ℝ) + τ) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
      _ ≤ 1 * (n : ℝ) ^ (-(1 : ℝ) + τ) :=
          mul_le_mul_of_nonneg_right hna (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(1 : ℝ) + τ) := one_mul _
      _ ≤ w.im := hw.2.2.2.1
  · rw [him_eq]
    calc w.im / γ ≤ τ⁻¹ / γMin := div_le_div₀ (inv_nonneg.mpr hτ.1.le) hw.2.2.2.2 hγMin hγ_lo
      _ = (τ * γMin)⁻¹ := by rw [div_eq_mul_inv, mul_inv]
      _ ≤ τ'⁻¹ := hinv_le

/-- General nested-product pushforward criterion: if `M.map uncurry = Measure.pi (uncurry ν')`,
then `M = Measure.pi (entryRowMeasure ν')`. -/
theorem eq_pi_entryRowMeasure_of_map_uncurry {a b : ℕ}
    {M : Measure (Fin a → Fin b → ℂ)} {ν' : Fin a → Fin b → Measure ℂ}
    [∀ i j, IsProbabilityMeasure (ν' i j)]
    (h : M.map (fun (Y : Fin a → Fin b → ℂ) (idx : Fin a × Fin b) ↦ Y idx.1 idx.2) =
      Measure.pi (fun idx : Fin a × Fin b ↦ ν' idx.1 idx.2)) :
    M = Measure.pi (entryRowMeasure ν') := by
  let e : (Fin a × Fin b → ℂ) → (Fin a → Fin b → ℂ) := fun f i j ↦ f (i, j)
  let g : (Fin a → Fin b → ℂ) → (Fin a × Fin b → ℂ) := fun Y idx ↦ Y idx.1 idx.2
  have he : Measurable e :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
  have hg : Measurable g :=
    measurable_pi_iff.mpr fun idx ↦ (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1)
  have hpi : (Measure.pi (entryRowMeasure ν')).map g =
      Measure.pi (fun idx : Fin a × Fin b ↦ ν' idx.1 idx.2) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hg (MeasurableSet.univ_pi hs)]
    have hpre : g ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : Fin a ↦ Set.univ.pi (fun j : Fin b ↦ s (i, j))) := by
      ext Y; simp [g, Set.mem_pi]
    have hrow : entryRowMeasure ν' = fun i ↦ Measure.pi (ν' i) :=
      funext fun i ↦ entryRowMeasure_def ν' i
    rw [hpre, hrow, Measure.pi_pi]
    simp_rw [Measure.pi_pi, Fintype.prod_prod_type]
  have heg : e ∘ g = id := by ext Y i j; rfl
  calc M = M.map (e ∘ g) := by rw [heg, Measure.map_id]
    _ = (M.map g).map e := (Measure.map_map he hg).symm
    _ = ((Measure.pi (entryRowMeasure ν')).map g).map e := by rw [h, hpi]
    _ = (Measure.pi (entryRowMeasure ν')).map (e ∘ g) := Measure.map_map he hg
    _ = Measure.pi (entryRowMeasure ν') := by rw [heg, Measure.map_id]

/-- Measurability of the four-part strong local law event for `sampleCovResolvent` and
`companionResolvent` on `Fin a → Fin b → ℂ`. -/
theorem measurableSet_localLaw_event {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {w : ℂ} (hw : w.im ≠ 0) (ε : ℝ) :
    let γ : ℝ := (a : ℝ) / b
    let m := mpStieltjesScaled 1 γ w
    let m_c := mpCompanionStieltjesScaled 1 γ w
    let Ψ := mpControl 1 γ b w
    let d := ‖mpStabilityDenom 1 γ w‖
    MeasurableSet {Y : Fin a → Fin b → ℂ |
      (∀ i j : Fin a,
        ‖sampleCovResolvent (Matrix.of Y) w i j - (if i = j then m else 0)‖ ≤ (b : ℝ) ^ ε * Ψ) ∧
      ‖((a : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m‖ ≤
        (b : ℝ) ^ ε / ((b : ℝ) * w.im) ∧
      ‖((b : ℂ)⁻¹) * (companionResolvent (Matrix.of Y) w).trace - m_c‖ ≤
        (b : ℝ) ^ ε / ((b : ℝ) * w.im) ∧
      ((b : ℝ) ^ (ε / 2) * Ψ ≤ d →
        ‖((a : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m‖ ≤
          (b : ℝ) ^ ε * Ψ ^ 2 / d)} := by
  intro γ m m_c Ψ d
  have hcont_G (i j : Fin a) : Continuous (fun Y : Fin a → Fin b → ℂ ↦
      sampleCovResolvent (Matrix.of Y) w i j) := by
    have hrew : (fun Y : Fin a → Fin b → ℂ ↦ sampleCovResolvent (Matrix.of Y) w i j) =
        fun Y ↦ linearizedResolvent (zeroRows (Matrix.of Y) ∅) w (Sum.inl i) (Sum.inl j) := by
      ext Y; rw [zeroRows_empty, linearizedResolvent_inl_inl _ hw]
    rw [hrew]; exact continuous_linearizedResolvent_entry hw ∅ (Sum.inl i) (Sum.inl j)
  have hcont_tr1 : Continuous (fun Y : Fin a → Fin b → ℂ ↦
      ((a : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace) := by
    have hrew : (fun Y : Fin a → Fin b → ℂ ↦
        ((a : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace) =
        fun Y ↦ ((a : ℂ)⁻¹) * ∑ i : Fin a, sampleCovResolvent (Matrix.of Y) w i i := by
      ext Y; simp [Matrix.trace]
    rw [hrew]; refine continuous_const.mul ?_
    exact continuous_finset_sum_complex Finset.univ fun i _ ↦ hcont_G i i
  have hcont_tr2 : Continuous (fun Y : Fin a → Fin b → ℂ ↦
      ((b : ℂ)⁻¹) * (companionResolvent (Matrix.of Y) w).trace - m_c) := by
    have hrew : (fun Y : Fin a → Fin b → ℂ ↦
        ((b : ℂ)⁻¹) * (companionResolvent (Matrix.of Y) w).trace - m_c) =
        fun Y ↦ (γ : ℂ) * (((a : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m) := by
      ext Y; exact companionTrace_sub_mpCompanionStieltjesScaled ha hb (Matrix.of Y) hw
    rw [hrew]; exact continuous_const.mul (hcont_tr1.sub continuous_const)
  have h1 : MeasurableSet {Y : Fin a → Fin b → ℂ | ∀ i j : Fin a,
      ‖sampleCovResolvent (Matrix.of Y) w i j - (if i = j then m else 0)‖ ≤ (b : ℝ) ^ ε * Ψ} := by
    have heq : {Y : Fin a → Fin b → ℂ | ∀ i j : Fin a,
        ‖sampleCovResolvent (Matrix.of Y) w i j - (if i = j then m else 0)‖ ≤ (b : ℝ) ^ ε * Ψ} =
        ⋂ i : Fin a, ⋂ j : Fin a,
          {Y | ‖sampleCovResolvent (Matrix.of Y) w i j - (if i = j then m else 0)‖ ≤
            (b : ℝ) ^ ε * Ψ} := by ext Y; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le ((hcont_G i j).sub continuous_const).norm continuous_const).measurableSet
  have h2 : MeasurableSet {Y : Fin a → Fin b → ℂ |
      ‖((a : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m‖ ≤
        (b : ℝ) ^ ε / ((b : ℝ) * w.im)} :=
    (isClosed_le (hcont_tr1.sub continuous_const).norm continuous_const).measurableSet
  have h3 : MeasurableSet {Y : Fin a → Fin b → ℂ |
      ‖((b : ℂ)⁻¹) * (companionResolvent (Matrix.of Y) w).trace - m_c‖ ≤
        (b : ℝ) ^ ε / ((b : ℝ) * w.im)} :=
    (isClosed_le hcont_tr2.norm continuous_const).measurableSet
  have h4 : MeasurableSet {Y : Fin a → Fin b → ℂ | (b : ℝ) ^ (ε / 2) * Ψ ≤ d →
      ‖((a : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m‖ ≤
        (b : ℝ) ^ ε * Ψ ^ 2 / d} := by
    by_cases hc : (b : ℝ) ^ (ε / 2) * Ψ ≤ d
    · have heq : {Y : Fin a → Fin b → ℂ | (b : ℝ) ^ (ε / 2) * Ψ ≤ d →
          ‖((a : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m‖ ≤
            (b : ℝ) ^ ε * Ψ ^ 2 / d} =
          {Y | ‖((a : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m‖ ≤
            (b : ℝ) ^ ε * Ψ ^ 2 / d} := by ext Y; simp [hc]
      rw [heq]
      exact (isClosed_le (hcont_tr1.sub continuous_const).norm continuous_const).measurableSet
    · have heq : {Y : Fin a → Fin b → ℂ | (b : ℝ) ^ (ε / 2) * Ψ ≤ d →
          ‖((a : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) w).trace - m‖ ≤
            (b : ℝ) ^ ε * Ψ ^ 2 / d} = Set.univ := by ext Y; simp [hc]
      rw [heq]; exact MeasurableSet.univ
  exact h1.inter (h2.inter (h3.inter h4))

/-- Pushforward of `Measure.pi (entryRowMeasure ν)` under scaled Hermitian transpose
`X ↦ (fun μ i ↦ c * star (X i μ))` equals `Measure.pi (entryRowMeasure ν')`. -/
private lemma map_scaledConjTranspose_pi {p n : ℕ} (ν : Fin p → Fin n → Measure ℂ)
    [∀ i μ, IsProbabilityMeasure (ν i μ)] (c : ℝ) :
    let f : ℂ → ℂ := fun z ↦ (c : ℂ) * star z
    let ν' : Fin n → Fin p → Measure ℂ := fun μ i ↦ (ν i μ).map f
    (Measure.pi (entryRowMeasure ν)).map (fun (X : Fin p → Fin n → ℂ) (μ : Fin n) (i : Fin p) ↦
      f (X i μ)) = Measure.pi (entryRowMeasure ν') := by
  intro f ν'
  have hf : Measurable f := (continuous_const.mul continuous_star).measurable
  let T : (Fin p → Fin n → ℂ) → (Fin n → Fin p → ℂ) := fun X μ i ↦ f (X i μ)
  let g : (Fin n → Fin p → ℂ) → (Fin n × Fin p → ℂ) := fun Y idx ↦ Y idx.1 idx.2
  have hT : Measurable T := measurable_pi_iff.mpr fun μ ↦ measurable_pi_iff.mpr fun i ↦
    hf.comp ((measurable_pi_apply μ).comp (measurable_pi_apply i))
  have hg : Measurable g :=
    measurable_pi_iff.mpr fun idx ↦ (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1)
  refine @eq_pi_entryRowMeasure_of_map_uncurry n p _ ν'
    (fun μ i ↦ (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance) ?_
  rw [Measure.map_map hg hT]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (hg.comp hT) (MeasurableSet.univ_pi hs)]
  have hpre : (g ∘ T) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin p ↦ Set.univ.pi (fun μ : Fin n ↦ f ⁻¹' s (μ, i))) := by
    ext X
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_pi, Set.mem_univ, forall_true_left,
      g, T, Prod.forall]
    exact ⟨fun h i μ ↦ h μ i, fun h μ i ↦ h i μ⟩
  have hrow : entryRowMeasure ν = fun i ↦ Measure.pi (ν i) :=
    funext fun i ↦ entryRowMeasure_def ν i
  rw [hpre, hrow, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Finset.prod_comm, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun μ _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply hf (hs (μ, i))]

/-- Exact resolvent relation between `companionResolvent X w` and the sample-covariance resolvent
of the scaled Hermitian transpose `Y = √(n / p) • Xᴴ`. -/
private lemma companionResolvent_eq_smul_transpose {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (X : Matrix (Fin p) (Fin n) ℂ) {w : ℂ} (hw : w.im ≠ 0) :
    let γ : ℝ := (p : ℝ) / n
    let Y : Matrix (Fin n) (Fin p) ℂ := ((Real.sqrt ((n : ℝ) / p) : ℝ) : ℂ) • Xᴴ
    companionResolvent X w = ((γ⁻¹ : ℝ) : ℂ) • sampleCovResolvent Y (w / (γ : ℂ)) := by
  intro γ Y
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ_pos : 0 < γ := div_pos hp_pos hn_pos
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_pos.ne'
  have hYY : Y * Yᴴ = ((γ⁻¹ : ℝ) : ℂ) • (Xᴴ * X) := by
    dsimp only [Y]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_pos hn_pos hp_pos).le]
    congr 2; dsimp only [γ]; rw [inv_div]
  have hmat : Y * Yᴴ - (w / (γ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) =
      ((γ⁻¹ : ℝ) : ℂ) • (Xᴴ * X - w • 1) := by
    rw [hYY, smul_sub, smul_smul, Complex.ofReal_inv, div_eq_inv_mul]
  have hw'_im : (w / (γ : ℂ)).im ≠ 0 := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
    exact mul_ne_zero (inv_ne_zero hγ_pos.ne') hw
  have hHermX : (Xᴴ * X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hunitX : IsUnit (Xᴴ * X - w • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    hHermX.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw)
  have hinv_eq : (Y * Yᴴ - (w / (γ : ℂ)) • 1)⁻¹ =
      (γ : ℂ) • (Xᴴ * X - w • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ := by
    have hdet : IsUnit (Xᴴ * X - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunitX
    have hmul : (Y * Yᴴ - (w / (γ : ℂ)) • 1) *
        ((γ : ℂ) • (Xᴴ * X - w • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) = 1 := by
      rw [hmat, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.ofReal_inv,
        mul_inv_cancel₀ hγC, one_smul, Matrix.mul_nonsing_inv _ hdet]
    have hHermY : (Y * Yᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hunitY : IsUnit (Y * Yᴴ - (w / (γ : ℂ)) • 1) :=
      hHermY.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw'_im)
    have hdetY : IsUnit (Y * Yᴴ - (w / (γ : ℂ)) • 1).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunitY
    calc (Y * Yᴴ - (w / (γ : ℂ)) • 1)⁻¹
        = (Y * Yᴴ - (w / (γ : ℂ)) • 1)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (Y * Yᴴ - (w / (γ : ℂ)) • 1)⁻¹ * ((Y * Yᴴ - (w / (γ : ℂ)) • 1) *
            ((γ : ℂ) • (Xᴴ * X - w • 1)⁻¹)) := by rw [hmul]
      _ = ((Y * Yᴴ - (w / (γ : ℂ)) • 1)⁻¹ * (Y * Yᴴ - (w / (γ : ℂ)) • 1)) *
            ((γ : ℂ) • (Xᴴ * X - w • 1)⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = (γ : ℂ) • (Xᴴ * X - w • 1)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hdetY, Matrix.one_mul]
  rw [companionResolvent_def, sampleCovResolvent_def, hinv_eq, smul_smul, Complex.ofReal_inv,
    inv_mul_cancel₀ hγC, one_smul]

/-- High-probability local law for the bottom-right `(Sum.inr μ, Sum.inr ν)` block of
`linearizedResolvent` on product entry measures `Measure.pi (entryRowMeasure ν)`. -/
theorem product_entry_linearizedResolvent_inr_inr_law {γMin γMax τ ε D : ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n p : ℕ), N₀ ≤ n → 1 ≤ p →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
      let P := Measure.pi (entryRowMeasure ν)
      let γ : ℝ := (p : ℝ) / n
      let m_c := mpCompanionStieltjesScaled 1 γ w
      let Ψ := mpControl 1 γ n w
      P.real {X : Fin p → Fin n → ℂ |
        ∀ μ₁ ν₁ : Fin n,
          ‖linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inr ν₁) -
            (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ (n : ℝ) ^ ε * Ψ}ᶜ ≤ (n : ℝ) ^ (-D) := by
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  obtain ⟨N₁, hN₁, hτ', hdom_div⟩ := div_gamma_mem_mpSpectralDomain hγMin hγ_le hτ
  set τ' : ℝ := min (τ / 2) (min (τ / (2 * max 1 γMax)) (τ * γMin / 2))
  obtain ⟨N_law, _, hlaw⟩ := product_entry_local_marchenko_pastur_law
    (γMin := γMax⁻¹) (γMax := γMin⁻¹) (τ := τ') (ε := ε / 2) (D := D + 1)
    (inv_pos.mpr hγMax) (inv_anti₀ hγMin hγ_le) hτ' (by linarith) (by linarith) μ
  set c_m := mpMinStieltjes γMax τ
  set C_scale : ℝ := (τ⁻¹ / γMin) * (γMax + Real.sqrt γMax / (τ * c_m) + 1) *
    max 1 (γMax ^ (ε / 2))
  obtain ⟨N_p, _, hNp⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := (N_law : ℝ) / γMin) (α := 1) one_pos
  obtain ⟨N_sc, _, hNsc⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := C_scale) (α := ε / 2) (by linarith)
  obtain ⟨N_pr, _, hNpr⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := γMin ^ (-(D + 1))) (α := 1) one_pos
  refine ⟨max (max N₁ N_p) (max N_sc N_pr),
    le_trans hN₁ (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom w hw ↦ ?_⟩
  intro P γ m_c Ψ
  have hn1 : 1 ≤ n := le_trans (le_trans hN₁ (le_trans (le_max_left _ _) (le_max_left _ _))) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hγ_pos : 0 < γ := hγMin.trans_le hγ_lo
  have hp_ge_Nlaw : N_law ≤ p := by
    have h1 := hNp n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hn_pos] at h1
    have h2 : (N_law : ℝ) ≤ γMin * n := by
      have := (div_le_iff₀ hγMin).mp h1; linarith
    have h3 : (N_law : ℝ) ≤ (p : ℝ) := h2.trans ((le_div_iff₀ hn_pos).mp hγ_lo)
    exact_mod_cast h3
  set c : ℝ := Real.sqrt ((n : ℝ) / p)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hn_pos hp_pos)
  let f : ℂ → ℂ := fun z ↦ (c : ℂ) * star z
  have hf_meas : Measurable f := (continuous_const.mul continuous_star).measurable
  let ν' : Fin n → Fin p → Measure ℂ := fun μ' i ↦ (ν i μ').map f
  have hmean' (μ' : Fin n) (i : Fin p) : ∫ z, z ∂(ν' μ' i) = 0 := by
    dsimp only [ν']
    change ∫ z, id z ∂((ν i μ').map f) = 0
    rw [integral_map hf_meas.aemeasurable aestronglyMeasurable_id]
    simp only [id_eq, f, integral_const_mul, Complex.star_def]
    rw [integral_conj, hmean i μ', map_zero, mul_zero]
  have hvar' (μ' : Fin n) (i : Fin p) : ∫ z, ‖z‖ ^ 2 ∂(ν' μ' i) = (p : ℝ)⁻¹ := by
    dsimp only [ν']
    have hc2 : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.pow 2
    rw [integral_map hf_meas.aemeasurable hc2.aestronglyMeasurable]
    have heq : (fun z : ℂ ↦ ‖f z‖ ^ 2) = fun z ↦ ((n : ℝ) / p) * ‖z‖ ^ 2 := by
      ext z; dsimp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, norm_star, mul_pow,
        Real.sq_sqrt (div_pos hn_pos hp_pos).le]
    rw [heq, integral_const_mul, hvar i μ']
    field_simp [hn_pos.ne', hp_pos.ne']
  have hmom' (μ' : Fin n) (i : Fin p) (r : ℕ) (hr : 1 ≤ r) :
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt p : ℝ) : ℂ) * z‖ ^ r) (ν' μ' i) ∧
      ∫ z : ℂ, ‖((Real.sqrt p : ℝ) : ℂ) * z‖ ^ r ∂(ν' μ' i) ≤ μ r := by
    have hcont : Continuous (fun z : ℂ ↦ ‖((Real.sqrt p : ℝ) : ℂ) * z‖ ^ r) :=
      ((continuous_const.mul continuous_id).norm).pow r
    have hcomp : (fun z : ℂ ↦ ‖((Real.sqrt p : ℝ) : ℂ) * f z‖ ^ r) =
        fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r := by
      ext z; dsimp only [f]
      rw [← mul_assoc, ← Complex.ofReal_mul, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, norm_star,
        Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc_pos.le),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      congr 2
      dsimp only [c]; rw [Real.sqrt_div hn_pos.le, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp_pos).ne']
    have horig := hmom i μ' r hr
    refine ⟨(integrable_map_measure hcont.aestronglyMeasurable hf_meas.aemeasurable).mpr
      (by simpa only [Function.comp_def, hcomp] using horig.1), ?_⟩
    dsimp only [ν']
    rw [integral_map hf_meas.aemeasurable hcont.aestronglyMeasurable]
    simpa only [hcomp] using horig.2
  have hγ'_lo : γMax⁻¹ ≤ (n : ℝ) / p := by
    rw [show (n : ℝ) / p = ((p : ℝ) / n)⁻¹ by rw [inv_div]]
    exact inv_anti₀ hγ_pos hγ_hi
  have hγ'_hi : (n : ℝ) / p ≤ γMin⁻¹ := by
    rw [show (n : ℝ) / p = ((p : ℝ) / n)⁻¹ by rw [inv_div]]
    exact inv_anti₀ hγMin hγ_lo
  have hw' := hdom_div n p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    hp hγ_lo hγ_hi hw
  have hw_unp := (mpSpectralDomain_def n τ w).mp hw
  have hw'_unp := (mpSpectralDomain_def p τ' (w / (γ : ℂ))).mp hw'
  have hlaw' := @hlaw p n hp_ge_Nlaw hn1 hγ'_lo hγ'_hi ν'
    (fun μ' i ↦ (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance)
    hmean' hvar' hmom' (w / (γ : ℂ)) hw'
  let T : (Fin p → Fin n → ℂ) → (Fin n → Fin p → ℂ) := fun X μ' i ↦ f (X i μ')
  have hT_meas : Measurable T := measurable_pi_iff.mpr fun μ' ↦ measurable_pi_iff.mpr fun i ↦
    hf_meas.comp ((measurable_pi_apply μ').comp (measurable_pi_apply i))
  have hmapT : P.map T = Measure.pi (entryRowMeasure ν') := map_scaledConjTranspose_pi ν c
  have hS'_meas := measurableSet_localLaw_event hn1 hp hw'_unp.1.ne' (ε / 2)
  have hsub : {X : Fin p → Fin n → ℂ |
      ∀ μ₁ ν₁ : Fin n,
        ‖linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inr ν₁) -
          (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ (n : ℝ) ^ ε * Ψ}ᶜ ⊆
      T ⁻¹' ({Y : Fin n → Fin p → ℂ |
        (∀ μ₁ ν₁ : Fin n,
          ‖sampleCovResolvent (Matrix.of Y) (w / (γ : ℂ)) μ₁ ν₁ -
            (if μ₁ = ν₁ then mpStieltjesScaled 1 ((n : ℝ) / p) (w / (γ : ℂ)) else 0)‖ ≤
            (p : ℝ) ^ (ε / 2) * mpControl 1 ((n : ℝ) / p) p (w / (γ : ℂ))) ∧
        ‖((n : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) (w / (γ : ℂ))).trace -
          mpStieltjesScaled 1 ((n : ℝ) / p) (w / (γ : ℂ))‖ ≤
            (p : ℝ) ^ (ε / 2) / ((p : ℝ) * (w / (γ : ℂ)).im) ∧
        ‖((p : ℂ)⁻¹) * (companionResolvent (Matrix.of Y) (w / (γ : ℂ))).trace -
          mpCompanionStieltjesScaled 1 ((n : ℝ) / p) (w / (γ : ℂ))‖ ≤
            (p : ℝ) ^ (ε / 2) / ((p : ℝ) * (w / (γ : ℂ)).im) ∧
        ((p : ℝ) ^ (ε / 2 / 2) * mpControl 1 ((n : ℝ) / p) p (w / (γ : ℂ)) ≤
            ‖mpStabilityDenom 1 ((n : ℝ) / p) (w / (γ : ℂ))‖ →
          ‖((n : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) (w / (γ : ℂ))).trace -
            mpStieltjesScaled 1 ((n : ℝ) / p) (w / (γ : ℂ))‖ ≤
            (p : ℝ) ^ (ε / 2) * mpControl 1 ((n : ℝ) / p) p (w / (γ : ℂ)) ^ 2 /
              ‖mpStabilityDenom 1 ((n : ℝ) / p) (w / (γ : ℂ))‖)}ᶜ) := by
    intro X hX hTX; refine hX fun μ₁ ν₁ ↦ ?_
    have hY_eq : Matrix.of (T X) = ((c : ℝ) : ℂ) • (Matrix.of X)ᴴ := by
      ext μ' i; simp [T, f]
    have hcomp := companionResolvent_eq_smul_transpose hp hn1 (Matrix.of X) hw_unp.1.ne'
    dsimp only at hcomp
    rw [← hY_eq] at hcomp
    change companionResolvent (Matrix.of X) w =
      ((γ⁻¹ : ℝ) : ℂ) • sampleCovResolvent (Matrix.of (T X)) (w / (γ : ℂ)) at hcomp
    have hdual := mpStieltjesScaled_inv_gamma hγ_pos hw_unp.1
    have hinv_eq : (n : ℝ) / p = γ⁻¹ := by dsimp only [γ]; rw [inv_div]
    have hent : linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inr ν₁) -
        (if μ₁ = ν₁ then w * m_c else 0) =
        (w / (γ : ℂ)) * (sampleCovResolvent (Matrix.of (T X)) (w / (γ : ℂ)) μ₁ ν₁ -
          (if μ₁ = ν₁ then mpStieltjesScaled 1 ((n : ℝ) / p) (w / (γ : ℂ)) else 0)) := by
      rw [linearizedResolvent_inr_inr _ hw_unp.1.ne', hcomp, Matrix.smul_apply, smul_eq_mul,
        hinv_eq, hdual]
      have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_pos.ne'
      dsimp only [m_c]
      split_ifs
      · simp only [Complex.ofReal_inv]; field_simp [hγC]
      · simp only [sub_zero, Complex.ofReal_inv]; field_simp [hγC]
    rw [hent, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le]
    have h1 := hTX.1 μ₁ ν₁
    have hctrl := mpControl_inv_gamma_le hγMin hγ_le hτ hn1 hp hγ_lo hγ_hi hw
    dsimp only at hctrl
    change mpControl 1 γ⁻¹ p (w / (γ : ℂ)) ≤
      (γMax + Real.sqrt γMax / (τ * c_m) + 1) * Ψ at hctrl
    rw [← hinv_eq] at hctrl
    have hp_pow : (p : ℝ) ^ (ε / 2) ≤ max 1 (γMax ^ (ε / 2)) * (n : ℝ) ^ (ε / 2) := by
      have hp_eq : (p : ℝ) = γ * n := by dsimp only [γ]; field_simp [hn_pos.ne']
      rw [hp_eq, Real.mul_rpow hγ_pos.le hn_pos.le]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow hγ_pos.le hγ_hi (by linarith)).trans (le_max_right _ _))
        (Real.rpow_nonneg hn_pos.le _)
    have hw_div : ‖w‖ / γ ≤ τ⁻¹ / γMin :=
      div_le_div₀ (inv_nonneg.mpr hτ.1.le) hw_unp.2.2.1 hγMin hγ_lo
    have hΨ_nn : 0 ≤ Ψ := mpControl_nonneg 1 γ n hw_unp.1.le
    have hτγ_nn : 0 ≤ τ⁻¹ / γMin := div_nonneg (inv_nonneg.mpr hτ.1.le) hγMin.le
    have hsc := hNsc n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    calc ‖w‖ / γ * ‖sampleCovResolvent (Matrix.of (T X)) (w / (γ : ℂ)) μ₁ ν₁ -
            (if μ₁ = ν₁ then mpStieltjesScaled 1 ((n : ℝ) / p) (w / (γ : ℂ)) else 0)‖
        ≤ (τ⁻¹ / γMin) * ((p : ℝ) ^ (ε / 2) * mpControl 1 ((n : ℝ) / p) p (w / (γ : ℂ))) :=
          mul_le_mul hw_div h1 (norm_nonneg _) hτγ_nn
      _ ≤ (τ⁻¹ / γMin) * ((max 1 (γMax ^ (ε / 2)) * (n : ℝ) ^ (ε / 2)) *
            ((γMax + Real.sqrt γMax / (τ * c_m) + 1) * Ψ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hp_pow hctrl (mpControl_nonneg _ _ _ hw'_unp.1.le) (by positivity))
            hτγ_nn
      _ = (C_scale * (n : ℝ) ^ (-(ε / 2))) * ((n : ℝ) ^ ε * Ψ) := by
          have hadd : (n : ℝ) ^ (-(ε / 2)) * (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          calc _ = (τ⁻¹ / γMin) * (γMax + Real.sqrt γMax / (τ * c_m) + 1) *
                max 1 (γMax ^ (ε / 2)) * ((n : ℝ) ^ (ε / 2) * Ψ) := by ring
            _ = (C_scale * (n : ℝ) ^ (-(ε / 2))) * ((n : ℝ) ^ ε * Ψ) := by
                dsimp only [C_scale]; rw [← hadd]; ring
      _ ≤ 1 * ((n : ℝ) ^ ε * Ψ) := mul_le_mul_of_nonneg_right hsc (by positivity)
      _ = (n : ℝ) ^ ε * Ψ := one_mul _
  set S' : Set (Fin n → Fin p → ℂ) := {Y |
    (∀ μ₁ ν₁ : Fin n,
      ‖sampleCovResolvent (Matrix.of Y) (w / (γ : ℂ)) μ₁ ν₁ -
        (if μ₁ = ν₁ then mpStieltjesScaled 1 ((n : ℝ) / p) (w / (γ : ℂ)) else 0)‖ ≤
        (p : ℝ) ^ (ε / 2) * mpControl 1 ((n : ℝ) / p) p (w / (γ : ℂ))) ∧
    ‖((n : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) (w / (γ : ℂ))).trace -
      mpStieltjesScaled 1 ((n : ℝ) / p) (w / (γ : ℂ))‖ ≤
        (p : ℝ) ^ (ε / 2) / ((p : ℝ) * (w / (γ : ℂ)).im) ∧
    ‖((p : ℂ)⁻¹) * (companionResolvent (Matrix.of Y) (w / (γ : ℂ))).trace -
      mpCompanionStieltjesScaled 1 ((n : ℝ) / p) (w / (γ : ℂ))‖ ≤
        (p : ℝ) ^ (ε / 2) / ((p : ℝ) * (w / (γ : ℂ)).im) ∧
    ((p : ℝ) ^ (ε / 2 / 2) * mpControl 1 ((n : ℝ) / p) p (w / (γ : ℂ)) ≤
        ‖mpStabilityDenom 1 ((n : ℝ) / p) (w / (γ : ℂ))‖ →
      ‖((n : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) (w / (γ : ℂ))).trace -
        mpStieltjesScaled 1 ((n : ℝ) / p) (w / (γ : ℂ))‖ ≤
        (p : ℝ) ^ (ε / 2) * mpControl 1 ((n : ℝ) / p) p (w / (γ : ℂ)) ^ 2 /
          ‖mpStabilityDenom 1 ((n : ℝ) / p) (w / (γ : ℂ))‖)}
  have hmeas_eq : P.real (T ⁻¹' S'ᶜ) = (Measure.pi (entryRowMeasure ν')).real S'ᶜ := by
    rw [← hmapT, measureReal_def, measureReal_def, Measure.map_apply hT_meas hS'_meas.compl]
  have hp_tail : (p : ℝ) ^ (-(D + 1)) ≤ (n : ℝ) ^ (-D) := by
    have hp_ge : γMin * n ≤ (p : ℝ) := (le_div_iff₀ hn_pos).mp hγ_lo
    have hpr := hNpr n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    calc (p : ℝ) ^ (-(D + 1))
        ≤ (γMin * n) ^ (-(D + 1)) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hγMin hn_pos) hp_ge (by linarith)
      _ = γMin ^ (-(D + 1)) * (n : ℝ) ^ (-(D + 1)) := Real.mul_rpow hγMin.le hn_pos.le
      _ = (γMin ^ (-(D + 1)) * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ (-D) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
      _ ≤ 1 * (n : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right hpr (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-D) := one_mul _
  have hP_prob : IsProbabilityMeasure P := by
    dsimp only [P]
    rw [show entryRowMeasure ν = fun i ↦ Measure.pi (ν i) from
      funext fun i ↦ entryRowMeasure_def ν i]
    infer_instance
  have hP_ne_top : P (T ⁻¹' S'ᶜ) ≠ ⊤ :=
    ((measure_mono (Set.subset_univ _)).trans_lt
      (by rw [@measure_univ _ _ P hP_prob]; exact ENNReal.one_lt_top)).ne
  have hmono : P.real {X : Fin p → Fin n → ℂ |
      ∀ μ₁ ν₁ : Fin n,
        ‖linearizedResolvent (Matrix.of X) w (Sum.inr μ₁) (Sum.inr ν₁) -
          (if μ₁ = ν₁ then w * m_c else 0)‖ ≤ (n : ℝ) ^ ε * Ψ}ᶜ ≤
      P.real (T ⁻¹' S'ᶜ) :=
    measureReal_mono hsub hP_ne_top
  exact (hmono.trans_eq hmeas_eq).trans (hlaw'.trans hp_tail)

/-- Algebraic bound on `‖mpStabilityDenom σ₀ γ' w ^ 2 - mpStabilityDenom 1 γ w ^ 2‖` when
`σ₀² γ' = γ` and `1 - σ₀² = n⁻¹`. -/
private lemma norm_mpStabilityDenom_sq_sub_le {γMax τ σ₀ γ γ' : ℝ} {n : ℕ} {w : ℂ}
    (hτ : 0 < τ) (hn : (0 : ℝ) < n) (hσ₀ : 0 < σ₀) (hγ : 0 < γ) (hγ' : 0 < γ')
    (hγ_hi : γ ≤ γMax) (hσγ : σ₀ ^ 2 * γ' = γ) (hσ₀_sub : 1 - σ₀ ^ 2 = (n : ℝ)⁻¹)
    (hw_im : 0 < w.im) (hw_norm : ‖w‖ ≤ τ⁻¹) :
    ‖mpStabilityDenom σ₀ γ' w ^ 2 - mpStabilityDenom 1 γ w ^ 2‖ ≤
      (4 * τ⁻¹ + 4 * γMax + 4) / n := by
  have h1 := mpStabilityDenom_sq zero_lt_one hγ.le hw_im
  have h2 := mpStabilityDenom_sq hσ₀ hγ'.le hw_im
  have hsum1 : marchenkoPasturLowerEdge γ + marchenkoPasturUpperEdge γ = 2 * (1 + γ) := by
    rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
    linear_combination 2 * Real.sq_sqrt hγ.le
  have hsum2 : marchenkoPasturLowerEdge γ' + marchenkoPasturUpperEdge γ' = 2 * (1 + γ') := by
    rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
    linear_combination 2 * Real.sq_sqrt hγ'.le
  have hprod1 : marchenkoPasturLowerEdge γ * marchenkoPasturUpperEdge γ = (1 - γ) ^ 2 := by
    rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
    calc (1 - Real.sqrt γ) ^ 2 * (1 + Real.sqrt γ) ^ 2
        = ((1 - Real.sqrt γ) * (1 + Real.sqrt γ)) ^ 2 := by ring
      _ = (1 - γ) ^ 2 := by congr 1; linear_combination -Real.sq_sqrt hγ.le
  have hprod2 : marchenkoPasturLowerEdge γ' * marchenkoPasturUpperEdge γ' = (1 - γ') ^ 2 := by
    rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
    calc (1 - Real.sqrt γ') ^ 2 * (1 + Real.sqrt γ') ^ 2
        = ((1 - Real.sqrt γ') * (1 + Real.sqrt γ')) ^ 2 := by ring
      _ = (1 - γ') ^ 2 := by congr 1; linear_combination -Real.sq_sqrt hγ'.le
  have hA : σ₀ ^ 2 * marchenkoPasturLowerEdge γ' + σ₀ ^ 2 * marchenkoPasturUpperEdge γ' =
      2 * (1 + γ) - 2 * (n : ℝ)⁻¹ := by
    have hstep : σ₀ ^ 2 * (marchenkoPasturLowerEdge γ' + marchenkoPasturUpperEdge γ') =
        2 * σ₀ ^ 2 + 2 * (σ₀ ^ 2 * γ') := by rw [hsum2]; ring
    linarith [hstep, hσγ, hσ₀_sub]
  have hB : (σ₀ ^ 2 * marchenkoPasturLowerEdge γ') * (σ₀ ^ 2 * marchenkoPasturUpperEdge γ') =
      (σ₀ ^ 2 - γ) ^ 2 := by
    have hstep : (σ₀ ^ 2 * marchenkoPasturLowerEdge γ') * (σ₀ ^ 2 * marchenkoPasturUpperEdge γ') =
        (σ₀ ^ 2) ^ 2 * (marchenkoPasturLowerEdge γ' * marchenkoPasturUpperEdge γ') := by ring
    rw [hstep, hprod2]
    have hstep2 : (σ₀ ^ 2) ^ 2 * (1 - γ') ^ 2 = (σ₀ ^ 2 - σ₀ ^ 2 * γ') ^ 2 := by ring
    rw [hstep2, hσγ]
  have halg : mpStabilityDenom σ₀ γ' w ^ 2 - mpStabilityDenom 1 γ w ^ 2 =
      (((2 * (n : ℝ)⁻¹ : ℝ) : ℂ) * w) +
        ((((σ₀ ^ 2 - γ) ^ 2 - (1 - γ) ^ 2 : ℝ) : ℂ)) := by
    rw [h1, h2]
    have hAC : ((σ₀ ^ 2 * marchenkoPasturLowerEdge γ' : ℝ) : ℂ) +
        ((σ₀ ^ 2 * marchenkoPasturUpperEdge γ' : ℝ) : ℂ) =
        2 * (1 + (γ : ℂ)) - 2 * (((n : ℝ)⁻¹ : ℝ) : ℂ) := by exact_mod_cast hA
    have hBC : ((σ₀ ^ 2 * marchenkoPasturLowerEdge γ' : ℝ) : ℂ) *
        ((σ₀ ^ 2 * marchenkoPasturUpperEdge γ' : ℝ) : ℂ) =
        (((σ₀ ^ 2 - γ) ^ 2 : ℝ) : ℂ) := by exact_mod_cast hB
    have hS1C : ((marchenkoPasturLowerEdge γ : ℝ) : ℂ) +
        ((marchenkoPasturUpperEdge γ : ℝ) : ℂ) = 2 * (1 + (γ : ℂ)) := by exact_mod_cast hsum1
    have hP1C : ((marchenkoPasturLowerEdge γ : ℝ) : ℂ) *
        ((marchenkoPasturUpperEdge γ : ℝ) : ℂ) = (((1 - γ) ^ 2 : ℝ) : ℂ) := by exact_mod_cast hprod1
    push_cast at hAC hBC hS1C hP1C ⊢
    linear_combination -w * hAC + hBC + w * hS1C - hP1C
  rw [halg]
  have htri := norm_add_le (((2 * (n : ℝ)⁻¹ : ℝ) : ℂ) * w)
    ((((σ₀ ^ 2 - γ) ^ 2 - (1 - γ) ^ 2 : ℝ) : ℂ))
  have hterm1 : ‖((2 * (n : ℝ)⁻¹ : ℝ) : ℂ) * w‖ ≤ 2 * τ⁻¹ / n := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    have := mul_le_mul_of_nonneg_left hw_norm (by positivity : 0 ≤ 2 * (n : ℝ)⁻¹)
    linarith
  have hterm2 : ‖(((σ₀ ^ 2 - γ) ^ 2 - (1 - γ) ^ 2 : ℝ) : ℂ)‖ ≤ (2 * γMax + 2) / n := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hfac : (σ₀ ^ 2 - γ) ^ 2 - (1 - γ) ^ 2 = -(n : ℝ)⁻¹ * (σ₀ ^ 2 + 1 - 2 * γ) := by
      linear_combination (σ₀ ^ 2 + 1 - 2 * γ) * (-hσ₀_sub)
    rw [hfac, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr hn.le), div_eq_mul_inv, mul_comm]
    have hσ_le1 : σ₀ ^ 2 ≤ 1 := by linarith [inv_nonneg.mpr hn.le]
    have habs : |σ₀ ^ 2 + 1 - 2 * γ| ≤ 2 * γMax + 2 := abs_le.mpr ⟨by linarith [sq_nonneg σ₀],
      by linarith [hγ]⟩
    exact mul_le_mul_of_nonneg_right habs (inv_nonneg.mpr hn.le)
  calc ‖_‖ ≤ 2 * τ⁻¹ / n + (2 * γMax + 2) / n := htri.trans (add_le_add hterm1 hterm2)
    _ ≤ (4 * τ⁻¹ + 4 * γMax + 4) / n := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith [inv_pos.mpr hτ, hγ.trans_le hγ_hi]) hn.le

/-- Bound on `‖z₂ - z₁‖` from `‖z₂² - z₁²‖ ≤ K₀ / n` for the column-deleted stability
denominators. -/
private lemma norm_mpStabilityDenom_sub_le {γMin σ₀ γ γ' K₀ : ℝ} {n : ℕ} {w : ℂ}
    (hγMin : 0 < γMin) (hK₀ : 0 < K₀) (hn1 : (1 : ℝ) ≤ n) (hσ₀ : 0 < σ₀)
    (hγ_lo : γMin ≤ γ) (hγ' : 0 < γ') (hσγ : σ₀ ^ 2 * γ' = γ) (hσ₀_sub : 1 - σ₀ ^ 2 = (n : ℝ)⁻¹)
    (hn_big : 4 / Real.sqrt γMin ≤ (n : ℝ)) (hw_im : 0 < w.im)
    (hz₁_im : 0 < (mpStabilityDenom 1 γ w).im) (hz₂_im : 0 < (mpStabilityDenom σ₀ γ' w).im)
    (hsq_diff : ‖mpStabilityDenom σ₀ γ' w ^ 2 - mpStabilityDenom 1 γ w ^ 2‖ ≤ K₀ / n) :
    ‖mpStabilityDenom σ₀ γ' w - mpStabilityDenom 1 γ w‖ ≤
      (Real.sqrt K₀ + K₀ / Real.sqrt (2 * γMin)) / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn1
  have hγ : 0 < γ := hγMin.trans_le hγ_lo
  set z₁ : ℂ := mpStabilityDenom 1 γ w
  set z₂ : ℂ := mpStabilityDenom σ₀ γ' w
  by_cases hre : 0 ≤ z₁.re * z₂.re
  · have hle : ‖z₂ - z₁‖ ≤ ‖z₂ + z₁‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      have h1 : 0 < z₁.im * z₂.im := mul_pos hz₁_im hz₂_im
      linarith
    have hsq : ‖z₂ - z₁‖ ^ 2 ≤ K₀ / n := by
      calc ‖z₂ - z₁‖ ^ 2 = ‖z₂ - z₁‖ * ‖z₂ - z₁‖ := sq _
        _ ≤ ‖z₂ - z₁‖ * ‖z₂ + z₁‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        _ = ‖z₂ ^ 2 - z₁ ^ 2‖ := by
            rw [← norm_mul, show (z₂ - z₁) * (z₂ + z₁) = z₂ ^ 2 - z₁ ^ 2 by ring]
        _ ≤ K₀ / n := hsq_diff
    have hrt := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_div hK₀.le] at hrt
    exact hrt.trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (div_nonneg hK₀.le (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
  · push Not at hre
    have h1im : (z₁ ^ 2).im = w.im * (2 * w.re - 2 * (1 + γ)) := by
      have h1 := mpStabilityDenom_sq zero_lt_one hγ.le hw_im
      have hsum1 : marchenkoPasturLowerEdge γ + marchenkoPasturUpperEdge γ = 2 * (1 + γ) := by
        rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
        linear_combination 2 * Real.sq_sqrt hγ.le
      dsimp only [z₁]; rw [h1, Complex.mul_im]
      simp only [one_pow, one_mul, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
        Complex.ofReal_im, sub_zero]
      linear_combination -w.im * hsum1
    have h2im : (z₂ ^ 2).im = w.im * (2 * w.re - 2 * (σ₀ ^ 2 + γ)) := by
      have h2 := mpStabilityDenom_sq hσ₀ hγ'.le hw_im
      have hsum2 : marchenkoPasturLowerEdge γ' + marchenkoPasturUpperEdge γ' = 2 * (1 + γ') := by
        rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
        linear_combination 2 * Real.sq_sqrt hγ'.le
      dsimp only [z₂]; rw [h2, Complex.mul_im]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      have hA : σ₀ ^ 2 * marchenkoPasturLowerEdge γ' + σ₀ ^ 2 * marchenkoPasturUpperEdge γ' =
          2 * (σ₀ ^ 2 + γ) := by
        have hstep : σ₀ ^ 2 * (marchenkoPasturLowerEdge γ' + marchenkoPasturUpperEdge γ') =
            2 * (σ₀ ^ 2 + σ₀ ^ 2 * γ') := by rw [hsum2]; ring
        rw [hσγ] at hstep; linarith
      linear_combination -w.im * hA
    have hprod_neg : (w.re - (1 + γ)) * (w.re - (σ₀ ^ 2 + γ)) < 0 := by
      have h2re1 : 2 * z₁.re * z₁.im = (z₁ ^ 2).im := by rw [sq, Complex.mul_im]; ring
      have h2re2 : 2 * z₂.re * z₂.im = (z₂ ^ 2).im := by rw [sq, Complex.mul_im]; ring
      have hprod_eq : (2 * z₁.re * z₁.im) * (2 * z₂.re * z₂.im) =
          (w.im * (2 * w.re - 2 * (1 + γ))) * (w.im * (2 * w.re - 2 * (σ₀ ^ 2 + γ))) := by
        rw [h2re1, h2re2, h1im, h2im]
      have h1 : 4 * (z₁.re * z₂.re) * (z₁.im * z₂.im) =
          4 * w.im ^ 2 * ((w.re - (1 + γ)) * (w.re - (σ₀ ^ 2 + γ))) := by
        linear_combination hprod_eq
      have hL_neg : 4 * (z₁.re * z₂.re) * (z₁.im * z₂.im) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hre) (mul_pos hz₁_im hz₂_im)
      have hR_pos : 0 < 4 * w.im ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hw_im)
      exact (pos_iff_neg_of_mul_neg (h1 ▸ hL_neg)).mp hR_pos
    have hre_band : |w.re - (1 + γ)| ≤ (n : ℝ)⁻¹ := by
      have hlo : σ₀ ^ 2 + γ < w.re := by
        by_contra hle; push Not at hle
        have h1 : w.re - (1 + γ) < 0 := by have := inv_pos.mpr hn_pos; linarith [hσ₀_sub]
        exact not_le.mpr hprod_neg (mul_nonneg_of_nonpos_of_nonpos h1.le (by linarith))
      have hhi : w.re < 1 + γ := by
        by_contra hle; push Not at hle
        have h2 : 0 < w.re - (σ₀ ^ 2 + γ) := by have := inv_pos.mpr hn_pos; linarith [hσ₀_sub]
        exact not_le.mpr hprod_neg (mul_nonneg (by linarith) h2.le)
      exact abs_le.mpr ⟨by linarith [hσ₀_sub], by linarith⟩
    have hinv_le : (n : ℝ)⁻¹ ≤ Real.sqrt γMin / 4 := by
      rw [inv_le_comm₀ hn_pos (div_pos (Real.sqrt_pos.mpr hγMin) (by norm_num))]
      have : (Real.sqrt γMin / 4)⁻¹ = 4 / Real.sqrt γMin := by field_simp
      rw [this]; exact hn_big
    have hsq_re : (z₁ ^ 2).re ≤ -(2 * γMin) := by
      have h1 := mpStabilityDenom_sq zero_lt_one hγ.le hw_im
      dsimp only [z₁]; rw [h1, Complex.mul_re]
      simp only [one_pow, one_mul, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
        Complex.ofReal_im, sub_zero]
      have heq : (w.re - marchenkoPasturLowerEdge γ) * (w.re - marchenkoPasturUpperEdge γ) =
          (w.re - (1 + γ)) ^ 2 - 4 * γ := by
        rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
        have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
        have hL : (1 - Real.sqrt γ) ^ 2 = (1 + γ) - 2 * Real.sqrt γ := by linear_combination hsq
        have hU : (1 + Real.sqrt γ) ^ 2 = (1 + γ) + 2 * Real.sqrt γ := by linear_combination hsq
        rw [hL, hU]; linear_combination -4 * hsq
      rw [heq]
      have hsq_le : (w.re - (1 + γ)) ^ 2 ≤ γMin / 16 := by
        have h1 : (w.re - (1 + γ)) ^ 2 ≤ (Real.sqrt γMin / 4) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hre_band.trans hinv_le) 2
        rw [div_pow, Real.sq_sqrt hγMin.le] at h1; norm_num at h1; exact h1
      have hwim_nn : 0 ≤ w.im * w.im := mul_self_nonneg w.im
      linarith [hsq_le, hγ_lo, hwim_nn]
    have hz₁_im_ge : Real.sqrt (2 * γMin) ≤ z₁.im := by
      have hre_sq : (z₁ ^ 2).re = z₁.re ^ 2 - z₁.im ^ 2 := by rw [sq, Complex.mul_re]; ring
      have hzr_nn : 0 ≤ z₁.re ^ 2 := sq_nonneg z₁.re
      exact Real.sqrt_le_iff.mpr ⟨hz₁_im.le, by linarith [hre_sq, hsq_re, hzr_nn]⟩
    have hsum_ge : Real.sqrt (2 * γMin) ≤ ‖z₂ + z₁‖ := by
      have := Complex.im_le_norm (z₂ + z₁); simp only [Complex.add_im] at this; linarith
    have hsum_pos : 0 < ‖z₂ + z₁‖ :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos two_pos hγMin)) hsum_ge
    have hdiv : ‖z₂ - z₁‖ ≤ (K₀ / n) / Real.sqrt (2 * γMin) := by
      have heq : ‖z₂ - z₁‖ = ‖z₂ ^ 2 - z₁ ^ 2‖ / ‖z₂ + z₁‖ := by
        rw [show z₂ ^ 2 - z₁ ^ 2 = (z₂ - z₁) * (z₂ + z₁) by ring, norm_mul,
          mul_div_cancel_right₀ _ hsum_pos.ne']
      rw [heq]
      exact div_le_div₀ (div_nonneg hK₀.le hn_pos.le) hsq_diff
        (Real.sqrt_pos.mpr (mul_pos two_pos hγMin)) hsum_ge
    have hrt_le : (n : ℝ)⁻¹ ≤ (Real.sqrt n)⁻¹ := by
      rw [inv_le_inv₀ hn_pos (Real.sqrt_pos.mpr hn_pos)]
      exact Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
    calc ‖z₂ - z₁‖ ≤ (K₀ / Real.sqrt (2 * γMin)) * (n : ℝ)⁻¹ := by refine hdiv.trans_eq ?_; ring
      _ ≤ (K₀ / Real.sqrt (2 * γMin)) * (Real.sqrt n)⁻¹ :=
            mul_le_mul_of_nonneg_left hrt_le (div_nonneg hK₀.le (Real.sqrt_nonneg _))
      _ = (K₀ / Real.sqrt (2 * γMin)) / Real.sqrt n := (div_eq_mul_inv _ _).symm
      _ ≤ (Real.sqrt K₀ + K₀ / Real.sqrt (2 * γMin)) / Real.sqrt n :=
            div_le_div_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)

/-- Spectral perturbation bound for deleting one column (`n ↦ n - 1`):
`‖s * mpStieltjesScaled 1 (p / (n - 1)) (s * w) - mpStieltjesScaled 1 (p / n) w‖ ≤ C / √n`
for `s = n / (n - 1)`. -/
theorem norm_colDrop_mpStieltjesScaled_sub_le {γMin γMax τ : ℝ} (hγMin : 0 < γMin)
    (hγ_le : γMin ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (C : ℝ) (N₁ : ℕ), 0 < C ∧ 2 ≤ N₁ ∧
      ∀ (n p : ℕ), N₁ ≤ n → 1 ≤ p → γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
        ∀ {w : ℂ}, w ∈ mpSpectralDomain n τ →
          let s : ℝ := (n : ℝ) / (n - 1 : ℕ)
          ‖(s : ℂ) * mpStieltjesScaled 1 ((p : ℝ) / (n - 1 : ℕ)) ((s : ℂ) * w) -
            mpStieltjesScaled 1 ((p : ℝ) / n) w‖ ≤ C / Real.sqrt n := by
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  set N₁ : ℕ := max 2 (Nat.ceil (4 / Real.sqrt γMin) + 2)
  set K₀ : ℝ := 4 * τ⁻¹ + 4 * γMax + 4
  set C_z : ℝ := Real.sqrt K₀ + K₀ / Real.sqrt (2 * γMin) + 1
  set C : ℝ := C_z / (2 * γMin * τ)
  have hK₀ : 0 < K₀ := by dsimp only [K₀]; have := inv_pos.mpr hτ.1; positivity
  have hC_z : 0 < C_z := by dsimp only [C_z]; positivity
  refine ⟨C, N₁, div_pos hC_z (mul_pos (mul_pos two_pos hγMin) hτ.1),
    le_max_left _ _, fun n p hn hp hγ_lo hγ_hi w hw ↦ ?_⟩
  rw [mpSpectralDomain_def] at hw
  intro s
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnm1_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n); simpa using this
  set σ₀ : ℝ := Real.sqrt (((n - 1 : ℕ) : ℝ) / n)
  have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos.mpr (div_pos hnm1_pos hn_pos)
  have hσ₀_sq : σ₀ ^ 2 = ((n - 1 : ℕ) : ℝ) / n := Real.sq_sqrt (div_pos hnm1_pos hn_pos).le
  have hσ₀_inv : (σ₀ ^ 2)⁻¹ = s := by rw [hσ₀_sq, inv_div]
  have hσ₀_sub : 1 - σ₀ ^ 2 = (n : ℝ)⁻¹ := by
    rw [hσ₀_sq, hnm1_cast]; field_simp [hn_pos.ne']; ring
  set γ : ℝ := (p : ℝ) / n
  set γ' : ℝ := (p : ℝ) / (n - 1 : ℕ)
  have hγ_pos : 0 < γ := hγMin.trans_le hγ_lo
  have hγ'_pos : 0 < γ' := div_pos (Nat.cast_pos.mpr hp) hnm1_pos
  have hσγ : σ₀ ^ 2 * γ' = γ := by
    rw [hσ₀_sq]; dsimp only [γ, γ']; field_simp [hn_pos.ne', hnm1_pos.ne']
  set u : ℂ := mpStieltjesScaled σ₀ γ' w
  have hu_eq : u = (s : ℂ) * mpStieltjesScaled 1 γ' ((s : ℂ) * w) := by
    dsimp only [u]; rw [mpStieltjesScaled_def, mpStieltjesScaled_one, ← Complex.ofReal_inv,
      hσ₀_inv, div_eq_inv_mul, ← Complex.ofReal_inv, hσ₀_inv]
  rw [← hu_eq]
  set z₁ : ℂ := mpStabilityDenom 1 γ w
  set z₂ : ℂ := mpStabilityDenom σ₀ γ' w
  have hdiff_eq : (2 : ℂ) * (γ : ℂ) * w * (u - mpStieltjesScaled 1 γ w) =
      (z₂ - z₁) - (((n : ℝ)⁻¹ : ℝ) : ℂ) := by
    dsimp only [z₁, z₂, u]; rw [mpStabilityDenom_def, mpStabilityDenom_def, hσγ]
    have hsub : σ₀ ^ 2 * (1 + γ') - (1 + γ) = -(n : ℝ)⁻¹ := by
      have : σ₀ ^ 2 * (1 + γ') = σ₀ ^ 2 + σ₀ ^ 2 * γ' := by ring
      rw [this, hσγ]; linarith
    have hsubC : ((σ₀ ^ 2 * (1 + γ') : ℝ) : ℂ) - ((1 + γ : ℝ) : ℂ) =
        -(((n : ℝ)⁻¹ : ℝ) : ℂ) := by exact_mod_cast hsub
    push_cast at hsubC ⊢
    linear_combination hsubC
  have hz₁_im : 0 < z₁.im := by
    dsimp only [z₁]; rw [mpStabilityDenom_def]
    have h1 := im_one_add_mul_mpStieltjesScaled_pos zero_lt_one hγ_pos.le hw.1
    have hrew : (2 : ℂ) * ((1 ^ 2 * γ : ℝ) : ℂ) * (1 + w * mpStieltjesScaled 1 γ w) =
        ((2 * γ : ℝ) : ℂ) * (1 + w * mpStieltjesScaled 1 γ w) := by push_cast; ring
    rw [hrew, Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul]
    have h2 : 0 < 2 * γ * (1 + w * mpStieltjesScaled 1 γ w).im :=
      mul_pos (mul_pos two_pos hγ_pos) h1
    linarith [hw.1]
  have hz₂_im : 0 < z₂.im := by
    dsimp only [z₂]; rw [mpStabilityDenom_def]
    have h1 := im_one_add_mul_mpStieltjesScaled_pos hσ₀_pos hγ'_pos.le hw.1
    have hrew : (2 : ℂ) * ((σ₀ ^ 2 * γ' : ℝ) : ℂ) * (1 + w * mpStieltjesScaled σ₀ γ' w) =
        ((2 * (σ₀ ^ 2 * γ') : ℝ) : ℂ) * (1 + w * mpStieltjesScaled σ₀ γ' w) := by push_cast; ring
    rw [hrew, Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul]
    have h2 : 0 < 2 * (σ₀ ^ 2 * γ') * (1 + w * mpStieltjesScaled σ₀ γ' w).im :=
      mul_pos (mul_pos two_pos (mul_pos (sq_pos_of_pos hσ₀_pos) hγ'_pos)) h1
    linarith [hw.1]
  have hsq_diff : ‖z₂ ^ 2 - z₁ ^ 2‖ ≤ K₀ / n :=
    norm_mpStabilityDenom_sq_sub_le hτ.1 hn_pos hσ₀_pos hγ_pos hγ'_pos hγ_hi hσγ hσ₀_sub
      hw.1 hw.2.2.1
  have hn_big : 4 / Real.sqrt γMin ≤ (n : ℝ) := by
    have hce : Nat.ceil (4 / Real.sqrt γMin) + 2 ≤ n := le_trans (le_max_right _ _) hn
    have h1 : 4 / Real.sqrt γMin ≤ (Nat.ceil (4 / Real.sqrt γMin) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / Real.sqrt γMin) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : _ ≤ n)
    linarith
  have hz_diff : ‖z₂ - z₁‖ ≤ (Real.sqrt K₀ + K₀ / Real.sqrt (2 * γMin)) / Real.sqrt n :=
    norm_mpStabilityDenom_sub_le hγMin hK₀ hn1 hσ₀_pos hγ_lo hγ'_pos hσγ hσ₀_sub hn_big hw.1
      hz₁_im hz₂_im hsq_diff
  have hrt_le : (n : ℝ)⁻¹ ≤ 1 / Real.sqrt n := by
    rw [one_div, inv_le_inv₀ hn_pos (Real.sqrt_pos.mpr hn_pos)]
    exact Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
  have hnum : ‖(2 : ℂ) * (γ : ℂ) * w * (u - mpStieltjesScaled 1 γ w)‖ ≤ C_z / Real.sqrt n := by
    rw [hdiff_eq]
    calc ‖(z₂ - z₁) - (((n : ℝ)⁻¹ : ℝ) : ℂ)‖
        ≤ ‖z₂ - z₁‖ + ‖(((n : ℝ)⁻¹ : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ (Real.sqrt K₀ + K₀ / Real.sqrt (2 * γMin)) / Real.sqrt n + 1 / Real.sqrt n := by
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          exact add_le_add hz_diff hrt_le
      _ = C_z / Real.sqrt n := by dsimp only [C_z]; ring
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hγ_pos.le] at hnum
  have hden_ge : 2 * γMin * τ ≤ 2 * γ * ‖w‖ := by
    nlinarith [mul_le_mul hγ_lo hw.2.1 hτ.1.le hγ_pos.le]
  have hden_pos : 0 < 2 * γ * ‖w‖ := by nlinarith [mul_pos hγMin hτ.1]
  have hdiv := (le_div_iff₀' hden_pos).mpr hnum
  calc ‖u - mpStieltjesScaled 1 γ w‖ ≤ C_z / Real.sqrt n / (2 * γ * ‖w‖) := hdiv
    _ ≤ C_z / Real.sqrt n / (2 * γMin * τ) :=
        div_le_div_of_nonneg_left (div_nonneg hC_z.le (Real.sqrt_nonneg _))
          (mul_pos (mul_pos two_pos hγMin) hτ.1) hden_ge
    _ = C / Real.sqrt n := by dsimp only [C]; ring

/-- Bijection decomposing `Fin n` into `μ₀` and `Fin (n - 1)` via `Fin.succAbove`. -/
def colInsertEquiv {n : ℕ} (hn : 2 ≤ n) (μ₀ : Fin n) : Unit ⊕ Fin (n - 1) ≃ Fin n :=
  Equiv.ofBijective
    (fun x : Unit ⊕ Fin (n - 1) ↦
      match x with
      | Sum.inl () => μ₀
      | Sum.inr k =>
          ((μ₀.cast (by omega : n = (n - 1) + 1)).succAbove k).cast
            (by omega : (n - 1) + 1 = n))
    (by
      have hcard : Fintype.card (Unit ⊕ Fin (n - 1)) = Fintype.card (Fin n) := by
        simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
      intro a b hab
      cases a with
      | inl ua =>
        cases b with
        | inl ub => rfl
        | inr kb =>
          exfalso
          have h1 : (μ₀.cast (by omega : n = (n - 1) + 1)).succAbove kb =
              μ₀.cast (by omega : n = (n - 1) + 1) := by
            ext; simpa using congrArg Fin.val hab.symm
          exact Fin.succAbove_ne _ kb h1
      | inr ka =>
        cases b with
        | inl ub =>
          exfalso
          have h1 : (μ₀.cast (by omega : n = (n - 1) + 1)).succAbove ka =
              μ₀.cast (by omega : n = (n - 1) + 1) := by
            ext; simpa using congrArg Fin.val hab
          exact Fin.succAbove_ne _ ka h1
        | inr kb =>
          congr 1
          have h1 : (μ₀.cast (by omega : n = (n - 1) + 1)).succAbove ka =
              (μ₀.cast (by omega : n = (n - 1) + 1)).succAbove kb := by
            ext; simpa using congrArg Fin.val hab
          exact Fin.succAbove_right_injective h1)

/-- Definitional expansion of `ProbabilityTheory.colInsertEquiv` at `Sum.inl ()`. -/
theorem colInsertEquiv_inl {n : ℕ} (hn : 2 ≤ n) (μ₀ : Fin n) :
    colInsertEquiv hn μ₀ (Sum.inl ()) = μ₀ := by
  rfl

/-- Column-insertion map `(v, Y) ↦ X` placing vector `v` in column `μ₀` and scaling the remaining
columns `Y` by `c⁻¹`. -/
def insertCol {p n : ℕ} (hn : 2 ≤ n) (μ₀ : Fin n) (c : ℝ)
    (v : Fin p → ℂ) (Y : Fin p → Fin (n - 1) → ℂ) : Fin p → Fin n → ℂ :=
  fun i μ ↦
    match (colInsertEquiv hn μ₀).symm μ with
    | Sum.inl _ => v i
    | Sum.inr k => ((c⁻¹ : ℝ) : ℂ) * Y i k

/-- Definitional expansion of `ProbabilityTheory.insertCol`. -/
theorem insertCol_def {p n : ℕ} (hn : 2 ≤ n) (μ₀ : Fin n) (c : ℝ)
    (v : Fin p → ℂ) (Y : Fin p → Fin (n - 1) → ℂ) (i : Fin p) (μ : Fin n) :
    insertCol hn μ₀ c v Y i μ =
      Sum.elim (fun _ ↦ v i) (fun k ↦ ((c⁻¹ : ℝ) : ℂ) * Y i k)
        ((colInsertEquiv hn μ₀).symm μ) := by
  unfold insertCol
  cases (colInsertEquiv hn μ₀).symm μ <;> rfl

/-- Evaluating `insertCol` on the inserted column `μ₀` recovers `v`. -/
theorem insertCol_self {p n : ℕ} (hn : 2 ≤ n) (μ₀ : Fin n) (c : ℝ)
    (v : Fin p → ℂ) (Y : Fin p → Fin (n - 1) → ℂ) (i : Fin p) :
    insertCol hn μ₀ c v Y i μ₀ = v i := by
  rw [insertCol_def, show (colInsertEquiv hn μ₀).symm μ₀ = Sum.inl () from
    (colInsertEquiv hn μ₀).symm_apply_eq.mpr (colInsertEquiv_inl hn μ₀).symm, Sum.elim_inl]

/-- Zeroing column `μ₀` of `insertCol hn μ₀ c v Y` removes all dependence on `v`. -/
theorem zeroCol_insertCol_indep {p n : ℕ} (hn : 2 ≤ n) (μ₀ : Fin n) (c : ℝ)
    (v : Fin p → ℂ) (Y : Fin p → Fin (n - 1) → ℂ) :
    zeroCol (Matrix.of (insertCol hn μ₀ c v Y)) μ₀ =
    zeroCol (Matrix.of (insertCol hn μ₀ c 0 Y)) μ₀ := by
  ext i μ'
  simp only [zeroCol_def, Matrix.of_apply]
  by_cases hμ' : μ' = μ₀
  · simp [hμ']
  · simp only [hμ', ↓reduceIte, insertCol_def]
    cases hEq : (colInsertEquiv hn μ₀).symm μ' with
    | inl u =>
      exfalso; apply hμ'
      have h1 := (colInsertEquiv hn μ₀).symm_apply_eq.mp hEq
      have hu : u = () := rfl
      rw [hu, colInsertEquiv_inl] at h1
      exact h1
    | inr k => rfl

/-- Exact Gram matrix identity after deleting column `μ₀` from `insertCol`. -/
private lemma zeroCol_insertCol_mul_conjTranspose {p n : ℕ} (hn : 2 ≤ n) (μ₀ : Fin n)
    (c : ℝ) (v : Fin p → ℂ) (Y : Fin p → Fin (n - 1) → ℂ) :
    zeroCol (Matrix.of (insertCol hn μ₀ c v Y)) μ₀ *
      (zeroCol (Matrix.of (insertCol hn μ₀ c v Y)) μ₀)ᴴ =
    (((c ^ 2)⁻¹ : ℝ) : ℂ) • (Matrix.of Y * (Matrix.of Y)ᴴ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, zeroCol_def]
  rw [← (colInsertEquiv hn μ₀).sum_comp]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, colInsertEquiv_inl]
  simp only [↓reduceIte, zero_mul, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : colInsertEquiv hn μ₀ (Sum.inr k) ≠ μ₀ := by
    intro heq
    have h2 : colInsertEquiv hn μ₀ (Sum.inr k) = colInsertEquiv hn μ₀ (Sum.inl ()) :=
      heq.trans (colInsertEquiv_inl hn μ₀).symm
    exact Sum.inr_ne_inl ((colInsertEquiv hn μ₀).injective h2)
  simp only [hne, ↓reduceIte, insertCol_def, Equiv.symm_apply_apply, Sum.elim_inr, map_mul,
    Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

/-- Exact resolvent identity after deleting column `μ₀` from `insertCol`. -/
theorem sampleCovResolvent_zeroCol_insertCol {p n : ℕ} (hn : 2 ≤ n) (μ₀ : Fin n)
    (v : Fin p → ℂ) (Y : Fin p → Fin (n - 1) → ℂ) {w : ℂ} (hw : w.im ≠ 0) :
    let c : ℝ := Real.sqrt ((n : ℝ) / (n - 1 : ℕ))
    let s : ℝ := (n : ℝ) / (n - 1 : ℕ)
    sampleCovResolvent (zeroCol (Matrix.of (insertCol hn μ₀ c v Y)) μ₀) w =
      (s : ℂ) • sampleCovResolvent (Matrix.of Y) ((s : ℂ) * w) := by
  intro c s
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := div_pos hn_pos hnm1_pos
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hc_sq : c ^ 2 = s := Real.sq_sqrt hs_pos.le
  set Z := zeroCol (Matrix.of (insertCol hn μ₀ c v Y)) μ₀
  have hZZ : Z * Zᴴ = ((s⁻¹ : ℝ) : ℂ) • (Matrix.of Y * (Matrix.of Y)ᴴ) := by
    simpa only [hc_sq] using zeroCol_insertCol_mul_conjTranspose hn μ₀ c v Y
  have hmat : Z * Zᴴ - w • (1 : Matrix (Fin p) (Fin p) ℂ) =
      ((s⁻¹ : ℝ) : ℂ) • (Matrix.of Y * (Matrix.of Y)ᴴ - ((s : ℂ) * w) • 1) := by
    rw [hZZ, smul_sub, smul_smul, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hsC, one_mul]
  have hw'_im : ((s : ℂ) * w).im ≠ 0 := by
    rw [Complex.im_ofReal_mul]; exact mul_ne_zero hs_pos.ne' hw
  have hHermZ : (Z * Zᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hHermY : (Matrix.of Y * (Matrix.of Y)ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hdetZ : IsUnit (Z * Zᴴ - w • (1 : Matrix (Fin p) (Fin p) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (hHermZ.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw))
  have hdetY : IsUnit (Matrix.of Y * (Matrix.of Y)ᴴ - ((s : ℂ) * w) • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (hHermY.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw'_im))
  have hmul : (Z * Zᴴ - w • 1) *
      ((s : ℂ) • (Matrix.of Y * (Matrix.of Y)ᴴ - ((s : ℂ) * w) • 1)⁻¹) = 1 := by
    rw [hmat, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.ofReal_inv,
      mul_inv_cancel₀ hsC, one_smul, Matrix.mul_nonsing_inv _ hdetY]
  rw [sampleCovResolvent_def, sampleCovResolvent_def]
  calc (Z * Zᴴ - w • 1)⁻¹ = (Z * Zᴴ - w • 1)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (Z * Zᴴ - w • 1)⁻¹ * ((Z * Zᴴ - w • 1) *
          ((s : ℂ) • (Matrix.of Y * (Matrix.of Y)ᴴ - ((s : ℂ) * w) • 1)⁻¹)) := by rw [hmul]
    _ = ((Z * Zᴴ - w • 1)⁻¹ * (Z * Zᴴ - w • 1)) *
          ((s : ℂ) • (Matrix.of Y * (Matrix.of Y)ᴴ - ((s : ℂ) * w) • 1)⁻¹) :=
          (Matrix.mul_assoc _ _ _).symm
    _ = (s : ℂ) • (Matrix.of Y * (Matrix.of Y)ᴴ - ((s : ℂ) * w) • 1)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hdetZ, Matrix.one_mul]

/-- Finite measure instance extracted from `IsProbabilityMeasure`. -/
theorem isFiniteMeasure_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] : IsFiniteMeasure P := inferInstance

/-- Probability measure instance for `Measure.pi (entryRowMeasure ν')` given entrywise
probability measures. -/
theorem isProbabilityMeasure_pi_entryRowMeasure {a b : ℕ}
    (ν' : Fin a → Fin b → Measure ℂ) [∀ i k, IsProbabilityMeasure (ν' i k)] :
    IsProbabilityMeasure (Measure.pi (entryRowMeasure ν')) := inferInstance

private lemma prod_prod_of_isProbabilityMeasure {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (Q : Measure α) (P' : Measure β) [IsProbabilityMeasure P']
    (s : Set α) (t : Set β) :
    (Q.prod P') (s ×ˢ t) = Q s * P' t :=
  Measure.prod_prod s t

/-- Exact product-measure factorization for column insertion `(v, Y) ↦ insertCol hn μ₀ c v Y`. -/
theorem map_insertCol_prod {p n : ℕ} (hn : 2 ≤ n) (ν : Fin p → Fin n → Measure ℂ)
    [∀ i μ, IsProbabilityMeasure (ν i μ)] (μ₀ : Fin n) {c : ℝ} (hc : 0 < c) :
    let f : ℂ → ℂ := fun z ↦ (c : ℂ) * z
    let ν' : Fin p → Fin (n - 1) → Measure ℂ :=
      fun i k ↦ (ν i (colInsertEquiv hn μ₀ (Sum.inr k))).map f
    let Q := Measure.pi (fun i : Fin p ↦ ν i μ₀)
    let P' := Measure.pi (entryRowMeasure ν')
    (Q.prod P').map (fun q ↦ insertCol hn μ₀ c q.1 q.2) = Measure.pi (entryRowMeasure ν) := by
  intro f ν' Q P'
  have hf : Measurable f := (continuous_const.mul continuous_id).measurable
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  let ψ : (Fin p → ℂ) × (Fin p → Fin (n - 1) → ℂ) → (Fin p → Fin n → ℂ) :=
    fun q ↦ insertCol hn μ₀ c q.1 q.2
  let g : (Fin p → Fin n → ℂ) → (Fin p × Fin n → ℂ) := fun X idx ↦ X idx.1 idx.2
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun μ ↦ by
    change Measurable (fun q : (Fin p → ℂ) × (Fin p → Fin (n - 1) → ℂ) ↦
      insertCol hn μ₀ c q.1 q.2 i μ)
    simp_rw [insertCol_def]
    cases (colInsertEquiv hn μ₀).symm μ with
    | inl u =>
      simp only [Sum.elim_inl]
      exact (measurable_pi_apply i).comp measurable_fst
    | inr k =>
      simp only [Sum.elim_inr]
      exact measurable_const.mul
        ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd))
  have hg : Measurable g :=
    measurable_pi_iff.mpr fun idx ↦ (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1)
  have hprob' (i : Fin p) (k : Fin (n - 1)) : IsProbabilityMeasure (ν' i k) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hrow' : entryRowMeasure ν' = fun i ↦ Measure.pi (ν' i) :=
    funext fun i ↦ entryRowMeasure_def ν' i
  have hP'_prob : IsProbabilityMeasure P' :=
    @isProbabilityMeasure_pi_entryRowMeasure p (n - 1) ν' hprob'
  refine eq_pi_entryRowMeasure_of_map_uncurry ?_
  rw [Measure.map_map hg hψ]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (hg.comp hψ) (MeasurableSet.univ_pi hs)]
  have hpre : (g ∘ ψ) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Fin p ↦ s (i, μ₀)) ×ˢ
      (Set.univ.pi fun i : Fin p ↦ Set.univ.pi fun k : Fin (n - 1) ↦
        (fun z : ℂ ↦ ((c⁻¹ : ℝ) : ℂ) * z) ⁻¹' s (i, colInsertEquiv hn μ₀ (Sum.inr k))) := by
    ext ⟨v, Y⟩
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod, g, ψ]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i k ↦ ?_⟩
      · simpa only [insertCol_self] using h (i, μ₀)
      · have hk := h (i, colInsertEquiv hn μ₀ (Sum.inr k))
        simpa only [insertCol_def, Equiv.symm_apply_apply, Sum.elim_inr] using hk
    · rintro ⟨hv, hY⟩ ⟨i, μ⟩
      rw [insertCol_def]
      cases hμ : (colInsertEquiv hn μ₀).symm μ with
      | inl u =>
        have hu : u = () := rfl
        have hμ_eq : μ = μ₀ := by
          have := (colInsertEquiv hn μ₀).symm_apply_eq.mp hμ
          rw [hu, colInsertEquiv_inl] at this; exact this
        subst hμ_eq; simpa only [Sum.elim_inl] using hv i
      | inr k =>
        have hμ_eq : μ = colInsertEquiv hn μ₀ (Sum.inr k) :=
          (colInsertEquiv hn μ₀).symm_apply_eq.mp hμ
        rw [hμ_eq, Sum.elim_inr]; exact hY i k
  rw [hpre, @prod_prod_of_isProbabilityMeasure _ _ _ _ Q P' hP'_prob]
  have hQ_eq : Q (Set.univ.pi fun i : Fin p ↦ s (i, μ₀)) = ∏ i : Fin p, ν i μ₀ (s (i, μ₀)) :=
    Measure.pi_pi _ _
  have hP'_eq : P' (Set.univ.pi fun i : Fin p ↦ Set.univ.pi fun k : Fin (n - 1) ↦
      (fun z : ℂ ↦ ((c⁻¹ : ℝ) : ℂ) * z) ⁻¹' s (i, colInsertEquiv hn μ₀ (Sum.inr k))) =
      ∏ i : Fin p, ∏ k : Fin (n - 1), ν' i k
        ((fun z : ℂ ↦ ((c⁻¹ : ℝ) : ℂ) * z) ⁻¹' s (i, colInsertEquiv hn μ₀ (Sum.inr k))) := by
    dsimp only [P']; rw [hrow', Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ Measure.pi_pi _ _
  rw [hQ_eq, hP'_eq, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Fintype.prod_equiv (colInsertEquiv hn μ₀)
      (fun x ↦ ν i (colInsertEquiv hn μ₀ x) (s (i, colInsertEquiv hn μ₀ x)))
      (fun y ↦ ν i y (s (i, y))) (fun _ ↦ rfl),
    Fintype.prod_sum_type,
    Fintype.prod_unique (f := fun u : Unit ↦
      ν i (colInsertEquiv hn μ₀ (Sum.inl u)) (s (i, colInsertEquiv hn μ₀ (Sum.inl u)))),
    colInsertEquiv_inl]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  dsimp only [ν']
  have hmeas_pre : MeasurableSet
      ((fun z : ℂ ↦ ((c⁻¹ : ℝ) : ℂ) * z) ⁻¹' s (i, colInsertEquiv hn μ₀ (Sum.inr k))) :=
    (continuous_const.mul continuous_id).measurable (hs _)
  rw [Measure.map_apply hf hmeas_pre]
  congr 1; ext z
  simp only [Set.mem_preimage, f, ← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ hcC, one_mul]

end CompanionBlockLaw

end ProbabilityTheory
