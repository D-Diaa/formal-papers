module

public import PaperLib.Probability.RandomMatrixUniversality.FluctuationExpansion

/-!
# Strong Local Semicircle Law Bootstrap Infrastructure

Deterministic resolvent estimates, fluctuation-set pullbacks, geometric bootstrap scales, and
vertical-chain improvement passes (under standard Lean axioms) for upgrading the weak local
semicircle law to the strong entrywise and averaged local semicircle laws via
Erdős--Yau--Yin fluctuation averaging.

## Main definitions

* `PaperLib.Probability.bootExp`: geometric bootstrap exponent sequence
  `α₀ = 1 / 4`, `α_{k + 1} = (1 + α_k) / 2` converging to `1`.
* `PaperLib.Probability.strongBootScale`: intermediate bootstrap control scale
  `Ψ_N(z) + (N Im z)^{-bootExp k}`.

## Main results

* `PaperLib.Probability.norm_rankOneError_le_sq`: quadratic `r`-scaled bound on `rankOneError`.
* `PaperLib.Probability.measureReal_fluctGoodSet_compl_le`: pullback of `(fluctGoodSet)ᶜ` from the
  product entry measure to `P`.
* `PaperLib.Probability.norm_trace_minorResolvent_sub_empty_le`: trace-minor difference bound.
* `PaperLib.Probability.localLawDomain_subset_of_le`,
  `PaperLib.Probability.localLawControl_le_three_rpow`,
  `PaperLib.Probability.strongBootScale_le_three_rpow`,
  `PaperLib.Probability.sqrt_strongBootScale_div_le`: domain monotonicity and scale contraction.
* `PaperLib.Probability.strong_pass_pointwise`, `PaperLib.Probability.strong_pass_chain`:
  deterministic pointwise and vertical-chain fluctuation-averaging improvement passes on
  `localLawDomain N τ E_max η_max`.

## References

* L. Erdős, H.-T. Yau, and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*,
  Adv. Math. 229 (2012), 1435--1515, DOI:10.1016/j.aim.2011.12.010.
* L. Erdős, A. Knowles, H.-T. Yau, and J. Yin, *The local semicircle law for a general class of
  random matrices*, Electron. J. Probab. 18 (2013), no. 59, 1--58, DOI:10.1214/EJP.v18-2473.
* L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes
  in Mathematics, vol. 28, American Mathematical Society, 2017, DOI:10.1090/cln/028.
-/

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace PaperLib.Probability

/-! ### Section 1: `rankOneError` bound, trace-minor difference, and `fluctGoodSet` pullback -/

section StrongLawHelpers

variable {N : ℕ}

/-- Quadratic `r`-scaled bound on `rankOneError`: when `c_lo / r ≤ ‖G_{ii}‖ ≤ C_hi / r` and
`‖G_{ij}‖ ≤ Φ / r²` (`i ≠ j`),
`‖rankOneError_i‖ ≤ c₂ C_hi / (N r) + (c₂ / c_lo) Φ² / r³`. -/
public theorem norm_rankOneError_le_sq {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 1 ≤ N)
    {z : ℂ} (hz : z.im ≠ 0) {r c_lo C_hi Φ : ℝ}
    (hr : 1 ≤ r) (hc_lo : 0 < c_lo) (_hC_hi : 0 ≤ C_hi) (hΦ : 0 ≤ Φ) (ω : Ω)
    (hlo : ∀ i : Fin N, c_lo / r ≤ ‖minorResolvent (H ω) ∅ z i i‖)
    (hhi : ∀ i : Fin N, ‖minorResolvent (H ω) ∅ z i i‖ ≤ C_hi / r)
    (hoff : ∀ i j : Fin N, i ≠ j → ‖minorResolvent (H ω) ∅ z i j‖ ≤ Φ / r ^ 2)
    (i : Fin N) :
    ‖rankOneError H P ∅ z i ω‖ ≤
      c₂ * C_hi / ((N : ℝ) * r) + (c₂ / c_lo) * Φ ^ 2 / r ^ 3 := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂ : 0 ≤ c₂ := le_trans hWd.1.le hWd.2.1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hGii_pos : 0 < ‖minorResolvent (H ω) ∅ z i i‖ :=
    lt_of_lt_of_le (div_pos hc_lo hr_pos) (hlo i)
  rw [rankOneError_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [minorResolvent_apply_of_mem_left (H ω) (insert i ∅) z (Finset.mem_insert_self i ∅) i,
      sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wignerEntryVar_nonneg H P i i)]
    have hvar : wignerEntryVar H P i i ≤ c₂ / (N : ℝ) := by
      rw [wignerEntryVar_def]; exact hWd.2.2.2.2.2.2.2.2.2.2 i i
    calc wignerEntryVar H P i i * ‖minorResolvent (H ω) ∅ z i i‖
        ≤ (c₂ / (N : ℝ)) * (C_hi / r) :=
          mul_le_mul hvar (hhi i) (norm_nonneg _) (by positivity)
      _ = c₂ * C_hi / ((N : ℝ) * r) := by ring
  · refine (norm_sum_le _ _).trans ?_
    have hterm (j : Fin N) (hj : j ∈ Finset.univ.erase i) :
        ‖(wignerEntryVar H P i j : ℂ) *
            (minorResolvent (H ω) ∅ z j j - minorResolvent (H ω) (insert i ∅) z j j)‖ ≤
          (c₂ / (N : ℝ)) * (Φ ^ 2 / (c_lo * r ^ 3)) := by
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wignerEntryVar_nonneg H P i j)]
      have hup := minorResolvent_rank_one_update (hW.isHermitian ω) ∅ hz
        (Finset.notMem_empty j) (Finset.notMem_empty j) (Finset.notMem_empty i) hji hji
      have hdiff : minorResolvent (H ω) ∅ z j j - minorResolvent (H ω) (insert i ∅) z j j =
          minorResolvent (H ω) ∅ z j i * minorResolvent (H ω) ∅ z i j /
            minorResolvent (H ω) ∅ z i i := by linear_combination hup
      rw [hdiff, norm_div, norm_mul]
      have hnum : ‖minorResolvent (H ω) ∅ z j i‖ * ‖minorResolvent (H ω) ∅ z i j‖ ≤
          (Φ / r ^ 2) * (Φ / r ^ 2) :=
        mul_le_mul (hoff j i hji) (hoff i j hji.symm) (norm_nonneg _) (by positivity)
      have hquot : ‖minorResolvent (H ω) ∅ z j i‖ * ‖minorResolvent (H ω) ∅ z i j‖ /
          ‖minorResolvent (H ω) ∅ z i i‖ ≤ Φ ^ 2 / (c_lo * r ^ 3) := by
        calc ‖minorResolvent (H ω) ∅ z j i‖ * ‖minorResolvent (H ω) ∅ z i j‖ /
              ‖minorResolvent (H ω) ∅ z i i‖
            ≤ ((Φ / r ^ 2) * (Φ / r ^ 2)) / (c_lo / r) :=
              div_le_div₀ (by positivity) hnum (div_pos hc_lo hr_pos) (hlo i)
          _ = Φ ^ 2 / (c_lo * r ^ 3) := by field_simp [hc_lo.ne', hr_pos.ne']
      have hvar_ij : wignerEntryVar H P i j ≤ c₂ / (N : ℝ) := by
        rw [wignerEntryVar_def]; exact hWd.2.2.2.2.2.2.2.2.2.2 i j
      exact mul_le_mul hvar_ij hquot (by positivity) (by positivity)
    calc ∑ j ∈ Finset.univ.erase i,
          ‖(wignerEntryVar H P i j : ℂ) *
            (minorResolvent (H ω) ∅ z j j - minorResolvent (H ω) (insert i ∅) z j j)‖
        ≤ ∑ _ ∈ Finset.univ.erase i, (c₂ / (N : ℝ)) * (Φ ^ 2 / (c_lo * r ^ 3)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase i).card : ℝ) *
            ((c₂ / (N : ℝ)) * (Φ ^ 2 / (c_lo * r ^ 3))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((c₂ / (N : ℝ)) * (Φ ^ 2 / (c_lo * r ^ 3))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.univ.erase i).card ≤ N :=
            (Finset.card_le_univ _).trans (by simp)
          exact_mod_cast hcard
      _ = (c₂ / c_lo) * Φ ^ 2 / r ^ 3 := by field_simp [hN_pos.ne', hc_lo.ne', hr_pos.ne']

/-- Pullback of `(fluctGoodSet H P z r c_lo Φ)ᶜ` from the product measure
`Measure.pi (wignerEntryMeasures H P)` back to `P` via `wignerUpper H`. -/
public theorem measureReal_fluctGoodSet_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    {z : ℂ} (hz : z.im ≠ 0) (r c_lo Φ : ℝ) :
    (Measure.pi (wignerEntryMeasures H P)).real (fluctGoodSet H P z r c_lo Φ)ᶜ ≤
      P.real {ω |
        (∃ i : Fin N, ‖minorResolvent (H ω) ∅ z i i‖ < c_lo / r) ∨
        (∃ i j : Fin N, i ≠ j ∧ Φ / r ^ 2 < ‖minorResolvent (H ω) ∅ z i j‖) ∨
        (∃ i : Fin N, Φ < ‖H ω i i - diagFluct H P ∅ z i ω‖)} := by
  have hmp := measurePreserving_wignerUpper hW
  have hmeas : MeasurableSet (fluctGoodSet H P z r c_lo Φ)ᶜ :=
    (measurableSet_fluctGoodSet H P z r c_lo Φ).compl
  have heq : (Measure.pi (wignerEntryMeasures H P)).real (fluctGoodSet H P z r c_lo Φ)ᶜ =
      P.real (wignerUpper H ⁻¹' (fluctGoodSet H P z r c_lo Φ)ᶜ) := by
    rw [measureReal_def, measureReal_def, hmp.measure_preimage hmeas.nullMeasurableSet]
  rw [heq]
  refine measureReal_mono ?_
  intro ω hω
  simp only [mem_preimage, mem_compl_iff, mem_fluctGoodSet_iff, not_and_or, not_forall,
    not_le] at hω
  rcases hω with ⟨i, hi⟩ | ⟨i, j, hij, hgt⟩ | ⟨i, hi⟩
  · rw [upperMatrix_wignerUpper (hW.isHermitian ω)] at hi
    exact Or.inl ⟨i, hi⟩
  · rw [upperMatrix_wignerUpper (hW.isHermitian ω)] at hgt
    exact Or.inr (Or.inl ⟨i, j, hij, hgt⟩)
  · rw [partialFluct_inv_minorResolvent_self_comp_wignerUpper hW ∅ hz
      (Finset.notMem_empty i) ω] at hi
    exact Or.inr (Or.inr ⟨i, hi⟩)

/-- Trace difference between `G^{(T)}` and `G^{(∅)}` is bounded by `|T| / Im z`. -/
public theorem norm_trace_minorResolvent_sub_empty_le {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) :
    ‖(minorResolvent A T z).trace - (minorResolvent A ∅ z).trace‖ ≤
      (T.card : ℝ) / z.im := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hstep := norm_trace_minorResolvent_sub_le_inv_im hA s hz ha
    rw [norm_sub_rev] at hstep
    have htri : ‖(minorResolvent A (insert a s) z).trace - (minorResolvent A ∅ z).trace‖ ≤
        ‖(minorResolvent A (insert a s) z).trace - (minorResolvent A s z).trace‖ +
          ‖(minorResolvent A s z).trace - (minorResolvent A ∅ z).trace‖ := by
      have := norm_add_le
        ((minorResolvent A (insert a s) z).trace - (minorResolvent A s z).trace)
        ((minorResolvent A s z).trace - (minorResolvent A ∅ z).trace)
      simpa [sub_add_sub_cancel] using this
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_div, one_div]
    linarith

/-- Self-normalized Ward-identity bound on `√(Im tr G^{(T)} / (N² η))` given a uniform diagonal
error bound `‖G_{jj} - m_sc‖ ≤ Λ` and `|T| ≤ 2`. -/
private lemma sqrt_trace_im_minorResolvent_div_le (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) (hT : T.card ≤ 2) {z : ℂ} (hz : 0 < z.im)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hdiag : ∀ j : Fin N,
      ‖minorResolvent A ∅ z j j -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤ Λ) :
    Real.sqrt ((minorResolvent A T z).trace.im / ((N : ℝ) ^ 2 * z.im)) ≤
      2 * (localLawControl N z + Real.sqrt (Λ / ((N : ℝ) * z.im))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htr_diff : (minorResolvent A T z).trace.im ≤
      (minorResolvent A ∅ z).trace.im + 2 / z.im := by
    have h1 := norm_trace_minorResolvent_sub_empty_le hA T hz
    have h2 : (minorResolvent A T z).trace.im - (minorResolvent A ∅ z).trace.im ≤
        ‖(minorResolvent A T z).trace - (minorResolvent A ∅ z).trace‖ := by
      rw [← Complex.sub_im]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h3 : (T.card : ℝ) / z.im ≤ 2 / z.im :=
      div_le_div_of_nonneg_right (by exact_mod_cast hT) hz.le
    linarith
  have htr_empty : (minorResolvent A ∅ z).trace.im ≤
      (N : ℝ) * ((resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im + Λ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
    calc ∑ j : Fin N, (minorResolvent A ∅ z j j).im
        ≤ ∑ _ : Fin N,
            ((resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im + Λ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj : (minorResolvent A ∅ z j j).im -
              (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im ≤ Λ := by
            rw [← Complex.sub_im]
            exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hdiag j)
          linarith
      _ = (N : ℝ) *
            ((resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im + Λ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_im_nn :
      0 ≤ (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
  have hrad : (minorResolvent A T z).trace.im / ((N : ℝ) ^ 2 * z.im) ≤
      (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im / ((N : ℝ) * z.im) +
        Λ / ((N : ℝ) * z.im) + 2 * (((N : ℝ) * z.im)⁻¹) ^ 2 := by
    calc (minorResolvent A T z).trace.im / ((N : ℝ) ^ 2 * z.im)
        ≤ ((N : ℝ) *
              ((resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im + Λ) +
              2 / z.im) /
            ((N : ℝ) ^ 2 * z.im) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im /
              ((N : ℝ) * z.im) +
            Λ / ((N : ℝ) * z.im) + 2 * (((N : ℝ) * z.im)⁻¹) ^ 2 := by
          field_simp [hN_pos.ne', hz.ne']
  set a := Real.sqrt
    ((resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im / ((N : ℝ) * z.im))
  set b := ((N : ℝ) * z.im)⁻¹
  set c := Real.sqrt (Λ / ((N : ℝ) * z.im))
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b := by positivity
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hsq_le : (minorResolvent A T z).trace.im / ((N : ℝ) ^ 2 * z.im) ≤
      (2 * (a + b + c)) ^ 2 := by
    have ha2 :
        a ^ 2 =
          (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im /
            ((N : ℝ) * z.im) :=
      Real.sq_sqrt (div_nonneg hm_im_nn (by positivity))
    have hc2 : c ^ 2 = Λ / ((N : ℝ) * z.im) := Real.sq_sqrt (div_nonneg hΛ (by positivity))
    have h1 : a ^ 2 + c ^ 2 + 2 * b ^ 2 ≤ (2 * (a + b + c)) ^ 2 := by nlinarith
    linarith
  have hres := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (by positivity)] at hres
  rw [localLawControl_def]
  linarith

/-- Off-diagonal entry bound from diagonal control, weak off-diagonal control, and Schur LDI. -/
private lemma norm_offDiag_le_of_schur {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) {z : ℂ} (hz : z.im ≠ 0)
    {c_lo a b : ℝ} (hc_lo_pos : 0 < c_lo) (hc_lo_le : c_lo ≤ 1) (ω : Ω)
    (hlo : ∀ k : Fin N, c_lo ≤ ‖minorResolvent (H ω) ∅ z k k‖)
    (hhi : ∀ k : Fin N, ‖minorResolvent (H ω) ∅ z k k‖ ≤ 2)
    (hweak_off : ∀ p q : Fin N, p ≠ q → ‖minorResolvent (H ω) ∅ z p q‖ ≤ c_lo / 4)
    {i j : Fin N} (hij : i ≠ j)
    (hHij : ‖H ω i j‖ ≤ a) (hbilin : ‖offDiagBilinear H ∅ z i j ω‖ ≤ b) :
    ‖minorResolvent (H ω) ∅ z i j‖ ≤ 6 * (a + b) := by
  have hup := minorResolvent_rank_one_update (hW.isHermitian ω) ∅ hz
    (Finset.notMem_empty j) (Finset.notMem_empty j) (Finset.notMem_empty i) hij.symm hij.symm
  have hGjj_i : ‖minorResolvent (H ω) (insert i ∅) z j j‖ ≤ 3 := by
    have hdiff : minorResolvent (H ω) (insert i ∅) z j j =
        minorResolvent (H ω) ∅ z j j -
          minorResolvent (H ω) ∅ z j i * minorResolvent (H ω) ∅ z i j /
            minorResolvent (H ω) ∅ z i i := by linear_combination -hup
    rw [hdiff]
    have hquot : ‖minorResolvent (H ω) ∅ z j i * minorResolvent (H ω) ∅ z i j /
        minorResolvent (H ω) ∅ z i i‖ ≤ 1 := by
      rw [norm_div, norm_mul]
      calc ‖minorResolvent (H ω) ∅ z j i‖ * ‖minorResolvent (H ω) ∅ z i j‖ /
            ‖minorResolvent (H ω) ∅ z i i‖
          ≤ ((c_lo / 4) * (c_lo / 4)) / c_lo :=
            div_le_div₀ (by positivity)
              (mul_le_mul (hweak_off j i hij.symm) (hweak_off i j hij) (norm_nonneg _)
                (by positivity))
              hc_lo_pos (hlo i)
        _ = c_lo / 16 := by field_simp [hc_lo_pos.ne']; ring
        _ ≤ 1 := by linarith
    have htri := norm_sub_le (minorResolvent (H ω) ∅ z j j)
      (minorResolvent (H ω) ∅ z j i * minorResolvent (H ω) ∅ z i j /
        minorResolvent (H ω) ∅ z i i)
    linarith [hhi j]
  have hsymm := minorResolvent_offDiag_symm_eq (hW.isHermitian ω) ∅ hz
    (Finset.notMem_empty i) (Finset.notMem_empty j) hij
  rw [← offDiagBilinear_def H ∅ z i j ω] at hsymm
  rw [hsymm, norm_mul, norm_mul, norm_neg]
  have hsub : ‖H ω i j - offDiagBilinear H ∅ z i j ω‖ ≤ a + b :=
    (norm_sub_le _ _).trans (add_le_add hHij hbilin)
  have hprod :
      ‖minorResolvent (H ω) ∅ z i i‖ *
        ‖minorResolvent (H ω) (insert i ∅) z j j‖ ≤ 6 := by
    calc ‖minorResolvent (H ω) ∅ z i i‖ * ‖minorResolvent (H ω) (insert i ∅) z j j‖
        ≤ 2 * 3 := mul_le_mul (hhi i) hGjj_i (norm_nonneg _) (by norm_num)
      _ = 6 := by norm_num
  calc ‖minorResolvent (H ω) ∅ z i i‖ * ‖minorResolvent (H ω) (insert i ∅) z j j‖ *
        ‖H ω i j - offDiagBilinear H ∅ z i j ω‖
      ≤ 6 * (a + b) := mul_le_mul hprod hsub (norm_nonneg _) (by norm_num)

/-- Monotonicity of `localLawDomain N τ E_max η_max` when shrinking `τ` and enlarging
`E_max` and `η_max`. -/
public theorem localLawDomain_subset_of_le (hN : 1 ≤ N) {τ₁ τ₂ E₁ E₂ η₁ η₂ : ℝ}
    (hτ : τ₁ ≤ τ₂) (hE : E₂ ≤ E₁) (hη : η₂ ≤ η₁) :
    localLawDomain N τ₂ E₂ η₂ ⊆ localLawDomain N τ₁ E₁ η₁ := by
  intro z hz
  rw [mem_localLawDomain_iff] at hz ⊢
  have hpow : (N : ℝ) ^ (-(1 : ℝ) + τ₁) ≤ (N : ℝ) ^ (-(1 : ℝ) + τ₂) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) (by linarith)
  exact ⟨hz.1.trans hE, hpow.trans hz.2.1, hz.2.2.trans hη⟩

end StrongLawHelpers

/-! ### Section 2: Bootstrap scales and deterministic improvement pass -/

section BootstrapPass

/-- Bootstrap exponent sequence `α₀ = 1/4`, `α_{k+1} = (1 + α_k) / 2` converging geometrically
to `1`. -/
public def bootExp : ℕ → ℝ
  | 0 => 1 / 4
  | k + 1 => (1 + bootExp k) / 2

public theorem bootExp_zero : bootExp 0 = 1 / 4 := by rfl

private lemma bootExp_succ (k : ℕ) : bootExp (k + 1) = (1 + bootExp k) / 2 := by rfl

public theorem one_sub_bootExp (k : ℕ) : 1 - bootExp k = (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => rw [bootExp_zero]; norm_num
  | succ k ih =>
    rw [bootExp_succ, pow_succ]
    linarith

private lemma bootExp_mem (k : ℕ) : 1 / 4 ≤ bootExp k ∧ bootExp k < 1 := by
  have h := one_sub_bootExp k
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hpow_le1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Bootstrap control scale `Ψ(z) + (N Im z)^{-bootExp k}`. -/
public def strongBootScale (N : ℕ) (z : ℂ) (k : ℕ) : ℝ :=
  localLawControl N z + ((N : ℝ) * z.im) ^ (-bootExp k)

public theorem strongBootScale_def (N : ℕ) (z : ℂ) (k : ℕ) :
    strongBootScale N z k = localLawControl N z + ((N : ℝ) * z.im) ^ (-bootExp k) := by rfl

public theorem localLawControl_le_strongBootScale (N : ℕ) {z : ℂ} (hz : 0 ≤ z.im) (k : ℕ) :
    localLawControl N z ≤ strongBootScale N z k := by
  rw [strongBootScale_def]
  have hnn : 0 ≤ ((N : ℝ) * z.im) ^ (-bootExp k) :=
    Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg N) hz) _
  linarith

public theorem strongBootScale_nonneg (N : ℕ) {z : ℂ} (hz : 0 ≤ z.im) (k : ℕ) :
    0 ≤ strongBootScale N z k :=
  (localLawControl_nonneg hz).trans (localLawControl_le_strongBootScale N hz k)

public theorem strongBootScale_anti_im {N : ℕ} (hN : 0 < N) (E : ℝ) {η₁ η₂ : ℝ}
    (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂) (k : ℕ) :
    strongBootScale N ((E : ℂ) + (η₂ : ℂ) * Complex.I) k ≤
      strongBootScale N ((E : ℂ) + (η₁ : ℂ) * Complex.I) k := by
  rw [strongBootScale_def, strongBootScale_def]
  refine add_le_add (localLawControl_anti_im hN E hη₁ hη) ?_
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hη₂ : 0 < η₂ := lt_of_lt_of_le hη₁ hη
  have him1 : ((E : ℂ) + (η₁ : ℂ) * Complex.I).im = η₁ := by simp
  have him2 : ((E : ℂ) + (η₂ : ℂ) * Complex.I).im = η₂ := by simp
  rw [him1, him2]
  have hα : 0 < bootExp k := lt_of_lt_of_le (by norm_num) (bootExp_mem k).1
  rw [Real.rpow_neg (mul_nonneg hN_pos.le hη₂.le),
    Real.rpow_neg (mul_nonneg hN_pos.le hη₁.le)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hN_pos hη₁) _)
    (Real.rpow_le_rpow (mul_nonneg hN_pos.le hη₁.le)
      (mul_le_mul_of_nonneg_left hη hN_pos.le) hα.le)

public theorem localLawControl_le_three_rpow {N : ℕ} (hN : 1 ≤ N) {τ E_max η_max : ℝ}
    (hτ : 0 < τ) {z : ℂ} (hz : z ∈ localLawDomain N τ E_max η_max) :
    localLawControl N z ≤ 3 * (N : ℝ) ^ (-(τ / 4)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hz_im : (N : ℝ) ^ (-(1 : ℝ) + τ) ≤ z.im := (mem_localLawDomain_iff.mp hz).2.1
  have hz_pos : 0 < z.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hz_im
  have hNη_ge : (N : ℝ) ^ τ ≤ (N : ℝ) * z.im := by
    calc (N : ℝ) ^ τ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + τ) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
      _ = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + τ) := by rw [Real.rpow_one]
      _ ≤ (N : ℝ) * z.im := mul_le_mul_of_nonneg_left hz_im hN_pos.le
  have hinv_le : ((N : ℝ) * z.im)⁻¹ ≤ (N : ℝ) ^ (-τ) := by
    rw [Real.rpow_neg hN_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos τ) hNη_ge
  have hm_im : (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im ≤ 1 :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
      (norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos)
  have hsqrt_le :
      Real.sqrt
          ((resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im /
            ((N : ℝ) * z.im)) ≤
        (N : ℝ) ^ (-(τ / 2)) := by
    have h1 :
        (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im / ((N : ℝ) * z.im) ≤
          ((N : ℝ) ^ (-(τ / 2))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      have hexp : -(τ / 2) * (2 : ℕ) = -τ := by push_cast; ring
      rw [hexp, div_eq_mul_inv]
      exact (mul_le_of_le_one_left (by positivity) hm_im).trans hinv_le
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (Real.rpow_nonneg hN_pos.le _))
  have h1 : (N : ℝ) ^ (-(τ / 2)) ≤ (N : ℝ) ^ (-(τ / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have h2 : (N : ℝ) ^ (-τ) ≤ (N : ℝ) ^ (-(τ / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  rw [localLawControl_def]
  have hnn : 0 ≤ (N : ℝ) ^ (-(τ / 4)) := Real.rpow_nonneg hN_pos.le _
  linarith

public theorem strongBootScale_le_three_rpow {N : ℕ} (hN : 1 ≤ N) {τ E_max η_max : ℝ}
    (hτ : 0 < τ) {z : ℂ} (hz : z ∈ localLawDomain N τ E_max η_max) (k : ℕ) :
    strongBootScale N z k ≤ 3 * (N : ℝ) ^ (-(τ / 4)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hz_im : (N : ℝ) ^ (-(1 : ℝ) + τ) ≤ z.im := (mem_localLawDomain_iff.mp hz).2.1
  have hz_pos : 0 < z.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hz_im
  have hNη_ge : (N : ℝ) ^ τ ≤ (N : ℝ) * z.im := by
    calc (N : ℝ) ^ τ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + τ) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
      _ = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + τ) := by rw [Real.rpow_one]
      _ ≤ (N : ℝ) * z.im := mul_le_mul_of_nonneg_left hz_im hN_pos.le
  have hinv_le : ((N : ℝ) * z.im)⁻¹ ≤ (N : ℝ) ^ (-τ) := by
    rw [Real.rpow_neg hN_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos τ) hNη_ge
  have hm_im : (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im ≤ 1 :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
      (norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos)
  have hsqrt_le :
      Real.sqrt
          ((resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im /
            ((N : ℝ) * z.im)) ≤
        (N : ℝ) ^ (-(τ / 2)) := by
    have h1 :
        (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im / ((N : ℝ) * z.im) ≤
          ((N : ℝ) ^ (-(τ / 2))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      have hexp : -(τ / 2) * (2 : ℕ) = -τ := by push_cast; ring
      rw [hexp, div_eq_mul_inv]
      exact (mul_le_of_le_one_left (by positivity) hm_im).trans hinv_le
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (Real.rpow_nonneg hN_pos.le _))
  have hpow_le : ((N : ℝ) * z.im) ^ (-bootExp k) ≤ (N : ℝ) ^ (-(τ / 4)) := by
    have hα := (bootExp_mem k).1
    have h1 : (N : ℝ) ^ (τ * bootExp k) ≤ ((N : ℝ) * z.im) ^ (bootExp k) := by
      rw [Real.rpow_mul hN_pos.le]
      exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hN_pos τ).le hNη_ge (by linarith)
    have h2 : ((N : ℝ) * z.im) ^ (-bootExp k) ≤ (N : ℝ) ^ (-(τ * bootExp k)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hN_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _) h1
    exact h2.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by nlinarith))
  have h1 : (N : ℝ) ^ (-(τ / 2)) ≤ (N : ℝ) ^ (-(τ / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have h2 : (N : ℝ) ^ (-τ) ≤ (N : ℝ) ^ (-(τ / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  rw [strongBootScale_def, localLawControl_def]
  linarith

public theorem sqrt_localLawControl_div_le {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) :
    Real.sqrt (localLawControl N z / ((N : ℝ) * z.im)) ≤ localLawControl N z := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hinv_le : ((N : ℝ) * z.im)⁻¹ ≤ localLawControl N z := by
    rw [localLawControl_def]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hΨ_nn : 0 ≤ localLawControl N z := localLawControl_nonneg hz.le
  have hsq : localLawControl N z / ((N : ℝ) * z.im) ≤ localLawControl N z ^ 2 := by
    rw [div_eq_mul_inv, sq]
    exact mul_le_mul_of_nonneg_left hinv_le hΨ_nn
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hΨ_nn)

public theorem sqrt_strongBootScale_div_le {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im)
    (k : ℕ) :
    Real.sqrt (strongBootScale N z k / ((N : ℝ) * z.im)) ≤ strongBootScale N z (k + 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNη_pos : 0 < (N : ℝ) * z.im := mul_pos hN_pos hz
  rw [strongBootScale_def, strongBootScale_def, add_div]
  have hx_nn : 0 ≤ localLawControl N z / ((N : ℝ) * z.im) :=
    div_nonneg (localLawControl_nonneg hz.le) hNη_pos.le
  have hy_nn : 0 ≤ ((N : ℝ) * z.im) ^ (-bootExp k) / ((N : ℝ) * z.im) :=
    div_nonneg (Real.rpow_nonneg hNη_pos.le _) hNη_pos.le
  have h1 : Real.sqrt (localLawControl N z / ((N : ℝ) * z.im) +
        ((N : ℝ) * z.im) ^ (-bootExp k) / ((N : ℝ) * z.im)) ≤
      Real.sqrt (localLawControl N z / ((N : ℝ) * z.im)) +
        Real.sqrt (((N : ℝ) * z.im) ^ (-bootExp k) / ((N : ℝ) * z.im)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    nlinarith [Real.sq_sqrt hx_nn, Real.sq_sqrt hy_nn,
      Real.sqrt_nonneg (localLawControl N z / ((N : ℝ) * z.im)),
      Real.sqrt_nonneg (((N : ℝ) * z.im) ^ (-bootExp k) / ((N : ℝ) * z.im))]
  have h2 : Real.sqrt (((N : ℝ) * z.im) ^ (-bootExp k) / ((N : ℝ) * z.im)) =
      ((N : ℝ) * z.im) ^ (-bootExp (k + 1)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hNη_pos, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hNη_pos.le, bootExp_succ]
    congr 1; ring
  rw [h2] at h1
  exact h1.trans (add_le_add (sqrt_localLawControl_div_le hN hz) le_rfl)

/-- Pointwise deterministic implication at a single spectral parameter `w` on
`localLawDomain N τ E_max η_max`: good events (G1)--(G5) imply
`wignerUpper H ω ∈ fluctGoodSet H P w 1 c_lo Φ`, and together with (G6) give the
self-consistent stability bounds. -/
public theorem strong_pass_pointwise {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ τ E_max η_max δ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 1 ≤ N) (hδ0 : 0 < δ)
    (hN_lo : 2 * (c₁ + c₂ + c₃) / (N : ℝ) ≤ min (c₁ / 16) 1)
    {w : ℂ} (hw : w ∈ localLawDomain N τ E_max η_max)
    {Bc Bn : ℝ} (hBc_nn : 0 ≤ Bc) (hΨ_le : localLawControl N w ≤ Bn)
    (hBc_hi : Bc ≤ 3 * (N : ℝ) ^ (-(τ / 4)))
    (hstep : Real.sqrt (Bc / ((N : ℝ) * w.im)) ≤ Bn)
    (hsmall_prior : 3 * (N : ℝ) ^ (δ - τ / 4) ≤
      min ((2 * (1 + E_max + η_max))⁻¹) (min (c₁ / 96) (1 / 2)))
    (hconst_off : 6 * (5 + E_max + η_max) ≤ (N : ℝ) ^ (3 * δ / 2))
    (hinvN_Φ : (N : ℝ)⁻¹ ≤ ((N : ℝ) ^ (3 * δ) * Bn) ^ 2)
    (hΦ_le1 : (N : ℝ) ^ (3 * δ) * Bn ≤ 1)
    (ω : Ω)
    (hG1 : ∀ i : Fin N,
      ‖minorResolvent (H ω) ∅ w i i -
          resolventTransform (TauCeti.Probability.semicircleReal 0 1) w‖ ≤
        (N : ℝ) ^ δ * Bc)
    (hG2 : ∀ i j : Fin N, i ≠ j →
      ‖minorResolvent (H ω) ∅ w i j‖ ≤ (2 * (1 + E_max + η_max))⁻¹ / 4)
    (hG3 : ∀ i j : Fin N, ‖H ω i j‖ ≤ (N : ℝ) ^ δ / Real.sqrt N)
    (hG4 : ∀ i : Fin N,
      ‖diagFluct H P ∅ w i ω‖ ≤
        (N : ℝ) ^ δ * Real.sqrt ((minorResolvent (H ω) (insert i ∅) w).trace.im /
          ((N : ℝ) ^ 2 * w.im)))
    (hG5 : ∀ i j : Fin N, i ≠ j →
      ‖offDiagBilinear H ∅ w i j ω‖ ≤
        (N : ℝ) ^ δ * Real.sqrt ((minorResolvent (H ω) (insert j (insert i ∅)) w).trace.im /
          ((N : ℝ) ^ 2 * w.im))) :
    let c_lo : ℝ := (2 * (1 + E_max + η_max))⁻¹
    let Φ : ℝ := (N : ℝ) ^ (3 * δ) * Bn
    (∀ i : Fin N, c_lo ≤ ‖minorResolvent (H ω) ∅ w i i‖) ∧
    (∀ i : Fin N, ‖minorResolvent (H ω) ∅ w i i‖ ≤ 2) ∧
    (∀ i j : Fin N, i ≠ j → ‖minorResolvent (H ω) ∅ w i j‖ ≤ Φ) ∧
    (∀ i : Fin N, ‖H ω i i - diagFluct H P ∅ w i ω‖ ≤ Φ) ∧
    (‖(N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ w i ω)‖ ≤
          (N : ℝ) ^ δ * Φ ^ 2 →
      let m := resolventTransform (TauCeti.Probability.semicircleReal 0 1) w
      let D := semicircleStabilityDenom 0 1 w
      let vavg : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (minorResolvent (H ω) ∅ w i i - m)
      (∀ i : Fin N, ‖minorResolvent (H ω) ∅ w i i - (m + vavg)‖ ≤
        (40 / c₁) * (1 + 2 * c₂ + c₂ / c_lo + c₃) * Φ) ∧
      ‖D * vavg + vavg ^ 2‖ ≤
        (2 * (1 + 2 * c₂ + c₂ / c_lo) + 6 * c₃ +
          (40 / c₁) * (2 + 80 / c₁) * (1 + 2 * c₂ + c₂ / c_lo + c₃) ^ 2) *
          (N : ℝ) ^ δ * Φ ^ 2) := by
  intro c_lo Φ
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc₁ : 0 < c₁ := hWd.1
  have hc₂ : 0 ≤ c₂ := le_trans hc₁.le hWd.2.1
  have hc₃ : 0 ≤ c₃ := hWd.2.2.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hw_dom := mem_localLawDomain_iff.mp hw
  have hw_im : 0 < w.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hw_dom.2.1
  have hE_nn : 0 ≤ E_max := (abs_nonneg w.re).trans hw_dom.1
  have hη_pos : 0 < η_max := hw_im.trans_le hw_dom.2.2
  have hc_lo_pos : 0 < c_lo := by positivity
  have hc_lo_le1 : c_lo ≤ 1 := by
    have : (1 : ℝ) ≤ 2 * (1 + E_max + η_max) := by linarith
    exact inv_le_one_of_one_le₀ this
  have hw_norm : ‖w‖ ≤ E_max + η_max := by
    have h1 : ‖w‖ ≤ |w.re| + |w.im| := by
      calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |w.re| + |w.im| := by simp
    rw [abs_of_pos hw_im] at h1
    linarith [hw_dom.1, hw_dom.2.2]
  have hm_lo :
      2 * c_lo ≤ ‖resolventTransform (TauCeti.Probability.semicircleReal 0 1) w‖ := by
    have h1 := norm_resolventTransform_semicircleReal_ge hw_im
    have h2 : 2 * c_lo = (1 + E_max + η_max)⁻¹ := by
      dsimp only [c_lo]; field_simp [(by positivity : (0 : ℝ) < 1 + E_max + η_max).ne']
    rw [h2]
    exact (inv_anti₀ (by positivity) (by linarith)).trans h1
  have hm_hi : ‖resolventTransform (TauCeti.Probability.semicircleReal 0 1) w‖ ≤ 1 :=
    norm_resolventTransform_semicircleReal_zero_one_le_one hw_im
  have hprior_le : (N : ℝ) ^ δ * Bc ≤ min c_lo (min (c₁ / 96) (1 / 2)) := by
    calc (N : ℝ) ^ δ * Bc
        ≤ (N : ℝ) ^ δ * (3 * (N : ℝ) ^ (-(τ / 4))) :=
          mul_le_mul_of_nonneg_left hBc_hi (Real.rpow_nonneg hN_pos.le _)
      _ = 3 * (N : ℝ) ^ (δ - τ / 4) := by
          rw [← mul_assoc, mul_comm ((N : ℝ) ^ δ) 3, mul_assoc, ← Real.rpow_add hN_pos,
            sub_eq_add_neg]
      _ ≤ min c_lo (min (c₁ / 96) (1 / 2)) := hsmall_prior
  have hdiag_c_lo (i : Fin N) : c_lo ≤ ‖minorResolvent (H ω) ∅ w i i‖ := by
    have htri := norm_sub_norm_le (resolventTransform (TauCeti.Probability.semicircleReal 0 1) w)
      (minorResolvent (H ω) ∅ w i i)
    rw [norm_sub_rev] at htri
    have h1 :
        ‖minorResolvent (H ω) ∅ w i i -
          resolventTransform (TauCeti.Probability.semicircleReal 0 1) w‖ ≤ c_lo :=
      (hG1 i).trans (hprior_le.trans (min_le_left _ _))
    linarith
  have hdiag_hi (i : Fin N) : ‖minorResolvent (H ω) ∅ w i i‖ ≤ 2 := by
    have htri := norm_sub_norm_le (minorResolvent (H ω) ∅ w i i)
      (resolventTransform (TauCeti.Probability.semicircleReal 0 1) w)
    have h1 :
        ‖minorResolvent (H ω) ∅ w i i -
          resolventTransform (TauCeti.Probability.semicircleReal 0 1) w‖ ≤ 1 / 2 :=
      (hG1 i).trans (hprior_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hBn_nn : 0 ≤ Bn := (localLawControl_nonneg hw_im.le).trans hΨ_le
  have hNδ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN_ge1 hδ0.le
  have hNδ2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (δ / 2) := Real.one_le_rpow hN_ge1 (by positivity)
  have hward (T : Finset (Fin N)) (hT : T.card ≤ 2) :
      Real.sqrt ((minorResolvent (H ω) T w).trace.im / ((N : ℝ) ^ 2 * w.im)) ≤
        4 * (N : ℝ) ^ (δ / 2) * Bn := by
    have h1 := sqrt_trace_im_minorResolvent_div_le hN (hW.isHermitian ω) T hT hw_im
      (mul_nonneg (Real.rpow_nonneg hN_pos.le _) hBc_nn) hG1
    have h2 : Real.sqrt ((N : ℝ) ^ δ * Bc / ((N : ℝ) * w.im)) =
        (N : ℝ) ^ (δ / 2) * Real.sqrt (Bc / ((N : ℝ) * w.im)) := by
      rw [mul_div_assoc, Real.sqrt_mul (Real.rpow_nonneg hN_pos.le _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hN_pos.le]
      congr 2; ring
    rw [h2] at h1
    have h3 :
        (N : ℝ) ^ (δ / 2) * Real.sqrt (Bc / ((N : ℝ) * w.im)) ≤ (N : ℝ) ^ (δ / 2) * Bn :=
      mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hN_pos.le _)
    have h4 : Bn ≤ (N : ℝ) ^ (δ / 2) * Bn := le_mul_of_one_le_left hBn_nn hNδ2_ge1
    linarith
  have hHij_Bn (i j : Fin N) :
      ‖H ω i j‖ ≤ (1 + E_max + η_max) * (N : ℝ) ^ (3 * δ / 2) * Bn := by
    have h1 := inv_sqrt_mul_le_localLawControl (hN := Nat.lt_of_lt_of_le Nat.zero_lt_one hN) hw_im
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have hinv_sqrt : (Real.sqrt N)⁻¹ ≤ (1 + E_max + η_max) * Bn := by
      calc (Real.sqrt N)⁻¹
          = (1 + ‖w‖) * (Real.sqrt N * (1 + ‖w‖))⁻¹ := by
            have hpos : 0 < 1 + ‖w‖ := by positivity
            field_simp [hsqrt_pos.ne', hpos.ne']
        _ ≤ (1 + E_max + η_max) * Bn :=
            mul_le_mul (by linarith) (h1.trans hΨ_le) (by positivity) (by positivity)
    have hpow : (N : ℝ) ^ δ ≤ (N : ℝ) ^ (3 * δ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    calc ‖H ω i j‖
        ≤ (N : ℝ) ^ δ * (Real.sqrt N)⁻¹ := by rw [← div_eq_mul_inv]; exact hG3 i j
      _ ≤ (N : ℝ) ^ (3 * δ / 2) * ((1 + E_max + η_max) * Bn) :=
          mul_le_mul hpow hinv_sqrt (by positivity) (Real.rpow_nonneg hN_pos.le _)
      _ = (1 + E_max + η_max) * (N : ℝ) ^ (3 * δ / 2) * Bn := by ring
  have hpow32 : (N : ℝ) ^ δ * (N : ℝ) ^ (δ / 2) = (N : ℝ) ^ (3 * δ / 2) := by
    rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hpow3 : (N : ℝ) ^ (3 * δ / 2) * (N : ℝ) ^ (3 * δ / 2) = (N : ℝ) ^ (3 * δ) := by
    rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hdiagF (i : Fin N) :
      ‖diagFluct H P ∅ w i ω‖ ≤ 4 * (N : ℝ) ^ (3 * δ / 2) * Bn := by
    have hcard : (insert i (∅ : Finset (Fin N))).card ≤ 2 := by simp
    calc ‖diagFluct H P ∅ w i ω‖
        ≤ (N : ℝ) ^ δ * (4 * (N : ℝ) ^ (δ / 2) * Bn) :=
          (hG4 i).trans (mul_le_mul_of_nonneg_left (hward _ hcard) (Real.rpow_nonneg hN_pos.le _))
      _ = 4 * ((N : ℝ) ^ δ * (N : ℝ) ^ (δ / 2)) * Bn := by ring
      _ = 4 * (N : ℝ) ^ (3 * δ / 2) * Bn := by rw [hpow32]
  have hbilinF (i j : Fin N) (hij : i ≠ j) :
      ‖offDiagBilinear H ∅ w i j ω‖ ≤ 4 * (N : ℝ) ^ (3 * δ / 2) * Bn := by
    have hcard : (insert j (insert i (∅ : Finset (Fin N)))).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    calc ‖offDiagBilinear H ∅ w i j ω‖
        ≤ (N : ℝ) ^ δ * (4 * (N : ℝ) ^ (δ / 2) * Bn) :=
          (hG5 i j hij).trans
            (mul_le_mul_of_nonneg_left (hward _ hcard) (Real.rpow_nonneg hN_pos.le _))
      _ = 4 * ((N : ℝ) ^ δ * (N : ℝ) ^ (δ / 2)) * Bn := by ring
      _ = 4 * (N : ℝ) ^ (3 * δ / 2) * Bn := by rw [hpow32]
  have hoff_Φ (i j : Fin N) (hij : i ≠ j) : ‖minorResolvent (H ω) ∅ w i j‖ ≤ Φ := by
    have h1 := norm_offDiag_le_of_schur hW hw_im.ne' hc_lo_pos hc_lo_le1 ω hdiag_c_lo hdiag_hi
      hG2 hij (hHij_Bn i j) (hbilinF i j hij)
    calc ‖minorResolvent (H ω) ∅ w i j‖
        ≤ 6 * ((1 + E_max + η_max) * (N : ℝ) ^ (3 * δ / 2) * Bn +
            4 * (N : ℝ) ^ (3 * δ / 2) * Bn) := h1
      _ = (6 * (5 + E_max + η_max)) * (N : ℝ) ^ (3 * δ / 2) * Bn := by ring
      _ ≤ (N : ℝ) ^ (3 * δ / 2) * (N : ℝ) ^ (3 * δ / 2) * Bn := by
          gcongr
      _ = Φ := by rw [hpow3]
  have hfluct_Φ (i : Fin N) : ‖H ω i i - diagFluct H P ∅ w i ω‖ ≤ Φ := by
    have h1 : 5 + E_max + η_max ≤ (N : ℝ) ^ (3 * δ / 2) := by
      have : 0 < 5 + E_max + η_max := by positivity
      linarith
    calc ‖H ω i i - diagFluct H P ∅ w i ω‖
        ≤ ‖H ω i i‖ + ‖diagFluct H P ∅ w i ω‖ := norm_sub_le _ _
      _ ≤ (1 + E_max + η_max) * (N : ℝ) ^ (3 * δ / 2) * Bn +
            4 * (N : ℝ) ^ (3 * δ / 2) * Bn :=
          add_le_add (hHij_Bn i i) (hdiagF i)
      _ = (5 + E_max + η_max) * (N : ℝ) ^ (3 * δ / 2) * Bn := by ring
      _ ≤ (N : ℝ) ^ (3 * δ / 2) * (N : ℝ) ^ (3 * δ / 2) * Bn := by gcongr
      _ = Φ := by rw [hpow3]
  refine ⟨hdiag_c_lo, hdiag_hi, hoff_Φ, hfluct_Φ, fun hG6 ↦ ?_⟩
  have hΦ_nn : 0 ≤ Φ := mul_nonneg (Real.rpow_nonneg hN_pos.le _) hBn_nn
  have hinvN_Φ1 : (N : ℝ)⁻¹ ≤ Φ := hinvN_Φ.trans (by nlinarith)
  have hr1 (i : Fin N) :
      ‖rankOneError H P ∅ w i ω‖ ≤ (2 * c₂ + c₂ / c_lo) * Φ ^ 2 := by
    have h0 := norm_rankOneError_le_sq hW hN hw_im.ne' (r := 1) (c_lo := c_lo) (C_hi := 2)
      (Φ := Φ) le_rfl hc_lo_pos (by norm_num) hΦ_nn ω (by simpa using hdiag_c_lo)
      (by simpa using hdiag_hi) (by simpa using hoff_Φ) i
    simp only [mul_one, one_pow, div_one] at h0
    have h1 : c₂ * 2 / (N : ℝ) ≤ (2 * c₂) * Φ ^ 2 := by
      rw [div_eq_mul_inv]
      calc c₂ * 2 * (N : ℝ)⁻¹ = (2 * c₂) * (N : ℝ)⁻¹ := by ring
        _ ≤ (2 * c₂) * Φ ^ 2 := mul_le_mul_of_nonneg_left hinvN_Φ (by positivity)
    linarith
  have hΥ_bd (i : Fin N) :
      ‖diagSchurError H P ∅ w i ω‖ ≤ (1 + 2 * c₂ + c₂ / c_lo) * Φ := by
    rw [diagSchurError_def]
    have hΦ2 : Φ ^ 2 ≤ Φ := by nlinarith
    have h2 : (2 * c₂ + c₂ / c_lo) * Φ ^ 2 ≤ (2 * c₂ + c₂ / c_lo) * Φ :=
      mul_le_mul_of_nonneg_left hΦ2 (by positivity)
    have htri := norm_add_le (H ω i i - diagFluct H P ∅ w i ω) (rankOneError H P ∅ w i ω)
    linarith [hfluct_Φ i, hr1 i]
  have hN_lo1 : (2 * c₁ + c₃) / (N : ℝ) ≤ c₁ / 2 := by
    have h1 : 2 * (c₁ + c₂ + c₃) / (N : ℝ) ≤ c₁ / 16 := hN_lo.trans (min_le_left _ _)
    have h2 : (2 * c₁ + c₃) / (N : ℝ) ≤ 2 * (c₁ + c₂ + c₃) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hN_pos.le
    linarith
  have hN_lo2 : c₃ / (N : ℝ) ≤ c₁ / 8 := by
    have h1 : 2 * (c₁ + c₂ + c₃) / (N : ℝ) ≤ c₁ / 16 := hN_lo.trans (min_le_left _ _)
    have h2 : c₃ / (N : ℝ) ≤ 2 * (c₁ + c₂ + c₃) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hN_pos.le
    linarith
  have hN_lo3 : c₃ / (N : ℝ) ≤ 1 := by
    have h1 : 2 * (c₁ + c₂ + c₃) / (N : ℝ) ≤ 1 := hN_lo.trans (min_le_right _ _)
    have h2 : c₃ / (N : ℝ) ≤ 2 * (c₁ + c₂ + c₃) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hN_pos.le
    linarith
  have hstab := generalized_wigner_selfConsistent_stability hN hc₁ hc₃
    (fun i j ↦ wignerEntryVar_symm hW i j)
    (fun i j ↦ wignerEntryVar_nonneg H P i j)
    (fun i j hij ↦ by simpa only [wignerEntryVar_def] using hWd.2.2.2.2.2.2.2.2.2.1 i j hij)
    (fun i ↦ by simpa only [wignerEntryVar_def] using hWd.2.2.2.2.2.2.2.2.1 i)
    hN_lo1 hN_lo2 hN_lo3 hw_im
    (E_Υ := (1 + 2 * c₂ + c₂ / c_lo) * Φ) (by positivity)
    (fun i ↦ minorResolvent_self_ne_zero (hW.isHermitian ω) ∅ hw_im.ne'
      (Finset.notMem_empty i))
    (fun i ↦ inv_minorResolvent_self_eq_selfConsistent hW ∅ hw_im.ne'
      (Finset.notMem_empty i) ω)
    hΥ_bd
    (fun i ↦ (hG1 i).trans (hprior_le.trans (min_le_right _ _)))
  dsimp only at hstab
  have hc3_Φ : c₃ / (N : ℝ) ≤ c₃ * Φ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinvN_Φ1 hc₃
  have hc3_Φ2 : c₃ / (N : ℝ) ≤ c₃ * Φ ^ 2 := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinvN_Φ hc₃
  refine ⟨fun i ↦ (hstab.1 i).trans ?_, ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  · have hΥavg :
        ‖(N : ℂ)⁻¹ * ∑ i : Fin N, diagSchurError H P ∅ w i ω‖ ≤
          (1 + 2 * c₂ + c₂ / c_lo) * (N : ℝ) ^ δ * Φ ^ 2 := by
      have hsplit : (N : ℂ)⁻¹ * ∑ i : Fin N, diagSchurError H P ∅ w i ω =
          (N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ w i ω) +
            (N : ℂ)⁻¹ * ∑ i : Fin N, rankOneError H P ∅ w i ω := by
        simp_rw [diagSchurError_def, Finset.sum_add_distrib, mul_add]
      rw [hsplit]
      have hravg : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, rankOneError H P ∅ w i ω‖ ≤
          (2 * c₂ + c₂ / c_lo) * Φ ^ 2 := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, rankOneError H P ∅ w i ω‖
            ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, (2 * c₂ + c₂ / c_lo) * Φ ^ 2 :=
              mul_le_mul_of_nonneg_left
                ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hr1 i)) (by positivity)
          _ = (2 * c₂ + c₂ / c_lo) * Φ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
      have hravg' : (2 * c₂ + c₂ / c_lo) * Φ ^ 2 ≤
          (2 * c₂ + c₂ / c_lo) * (N : ℝ) ^ δ * Φ ^ 2 := by
        have h1 : (2 * c₂ + c₂ / c_lo) ≤ (2 * c₂ + c₂ / c_lo) * (N : ℝ) ^ δ :=
          le_mul_of_one_le_right (by positivity) hNδ_ge1
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg Φ)
      have htri := norm_add_le
        ((N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ w i ω))
        ((N : ℂ)⁻¹ * ∑ i : Fin N, rankOneError H P ∅ w i ω)
      linarith
    have hE_sum : (1 + 2 * c₂ + c₂ / c_lo) * Φ + c₃ / (N : ℝ) ≤
        (1 + 2 * c₂ + c₂ / c_lo + c₃) * Φ := by linarith
    have hE_sq : ((1 + 2 * c₂ + c₂ / c_lo) * Φ + c₃ / (N : ℝ)) ^ 2 ≤
        (1 + 2 * c₂ + c₂ / c_lo + c₃) ^ 2 * (N : ℝ) ^ δ * Φ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hE_sum 2
      rw [mul_pow] at h1
      have h2 : (1 + 2 * c₂ + c₂ / c_lo + c₃) ^ 2 ≤
          (1 + 2 * c₂ + c₂ / c_lo + c₃) ^ 2 * (N : ℝ) ^ δ :=
        le_mul_of_one_le_right (by positivity) hNδ_ge1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg Φ))
    have hc3_δ : c₃ / (N : ℝ) ≤ c₃ * (N : ℝ) ^ δ * Φ ^ 2 := by
      have h1 : c₃ ≤ c₃ * (N : ℝ) ^ δ := le_mul_of_one_le_right hc₃ hNδ_ge1
      exact hc3_Φ2.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg Φ))
    have hquad_nn : 0 ≤ (40 / c₁) * (2 + 80 / c₁) := by positivity
    have hterm3 := mul_le_mul_of_nonneg_left hE_sq hquad_nn
    linarith [hstab.2]

/-- Deterministic chain step: given `strong_pass_pointwise` hypotheses along the vertical chain
`z_0, ..., z_M` (`z_M = z`) in `localLawDomain N τ E_max η_max` with `16 ≤ Im z_0`,
`quadratic_chain_induction` delivers the improved entrywise and averaged bounds at `z`. -/
public theorem strong_pass_chain {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ τ E_max η_max ε δ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN256 : 256 ≤ N)
    (hτ0 : 0 < τ) (hδ0 : 0 < δ) (hδε : 16 * δ ≤ ε)
    (hN_lo : 2 * (c₁ + c₂ + c₃) / (N : ℝ) ≤ min (c₁ / 16) 1)
    {B_curr B_next : ℂ → ℝ}
    (hB_lo : ∀ w ∈ localLawDomain N τ E_max η_max, localLawControl N w ≤ B_next w)
    (hB_curr_nn : ∀ w ∈ localLawDomain N τ E_max η_max, 0 ≤ B_curr w)
    (hB_curr_hi : ∀ w ∈ localLawDomain N τ E_max η_max,
      B_curr w ≤ 3 * (N : ℝ) ^ (-(τ / 4)))
    (hB_next_anti : ∀ E η₁ η₂ : ℝ, 0 < η₁ → η₁ ≤ η₂ →
      ((E : ℂ) + (η₁ : ℂ) * Complex.I) ∈ localLawDomain N τ E_max η_max →
      ((E : ℂ) + (η₂ : ℂ) * Complex.I) ∈ localLawDomain N τ E_max η_max →
      B_next ((E : ℂ) + (η₂ : ℂ) * Complex.I) ≤
        B_next ((E : ℂ) + (η₁ : ℂ) * Complex.I))
    (hB_step : ∀ w ∈ localLawDomain N τ E_max η_max,
      Real.sqrt (B_curr w / ((N : ℝ) * w.im)) ≤ B_next w)
    (hsmall_prior : 3 * (N : ℝ) ^ (δ - τ / 4) ≤
      min ((2 * (1 + E_max + η_max))⁻¹) (min (c₁ / 96) (1 / 2)))
    (hconst_off : 6 * (5 + E_max + η_max) ≤ (N : ℝ) ^ (3 * δ / 2))
    (hinvN_Φ : ∀ w ∈ localLawDomain N τ E_max η_max,
      (N : ℝ)⁻¹ ≤ ((N : ℝ) ^ (3 * δ) * B_next w) ^ 2)
    (hΦ_le1 : ∀ w ∈ localLawDomain N τ E_max η_max, (N : ℝ) ^ (3 * δ) * B_next w ≤ 1)
    (hCy_le : (40 / c₁) * (1 + 2 * c₂ + c₂ / (2 * (1 + E_max + η_max))⁻¹ + c₃) + 5 ≤
      (N : ℝ) ^ (ε / 2))
    (hCr_le : 2 * (1 + 2 * c₂ + c₂ / (2 * (1 + E_max + η_max))⁻¹) + 6 * c₃ +
      (40 / c₁) * (2 + 80 / c₁) *
        (1 + 2 * c₂ + c₂ / (2 * (1 + E_max + η_max))⁻¹ + c₃) ^ 2 ≤ (N : ℝ) ^ δ)
    {z : ℂ} (z_ch : Fin (M + 1) → ℂ)
    (hz_dom : ∀ k, z_ch k ∈ localLawDomain N τ E_max η_max)
    (hre_ch : ∀ k, (z_ch k).re = z.re)
    (him0 : 16 ≤ (z_ch 0).im)
    (hz_last : z_ch (Fin.last M) = z)
    (him_anti : ∀ k : Fin M, (z_ch k.succ).im ≤ (z_ch k.castSucc).im)
    (him_step : ∀ k : Fin M, (z_ch k.castSucc).im - (z_ch k.succ).im ≤ ((N : ℝ) ^ 3)⁻¹)
    (ω : Ω)
    (hG1 : ∀ k, ∀ i : Fin N,
      ‖minorResolvent (H ω) ∅ (z_ch k) i i -
          resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch k)‖ ≤
        (N : ℝ) ^ δ * B_curr (z_ch k))
    (hG2 : ∀ k, ∀ i j : Fin N, i ≠ j →
      ‖minorResolvent (H ω) ∅ (z_ch k) i j‖ ≤ (2 * (1 + E_max + η_max))⁻¹ / 4)
    (hG3 : ∀ i j : Fin N, ‖H ω i j‖ ≤ (N : ℝ) ^ δ / Real.sqrt N)
    (hG4 : ∀ k, ∀ i : Fin N,
      ‖diagFluct H P ∅ (z_ch k) i ω‖ ≤
        (N : ℝ) ^ δ * Real.sqrt ((minorResolvent (H ω) (insert i ∅) (z_ch k)).trace.im /
          ((N : ℝ) ^ 2 * (z_ch k).im)))
    (hG5 : ∀ k, ∀ i j : Fin N, i ≠ j →
      ‖offDiagBilinear H ∅ (z_ch k) i j ω‖ ≤
        (N : ℝ) ^ δ * Real.sqrt
          ((minorResolvent (H ω) (insert j (insert i ∅)) (z_ch k)).trace.im /
          ((N : ℝ) ^ 2 * (z_ch k).im)))
    (hG6 : ∀ k,
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ (z_ch k) i ω)‖ ≤
        (N : ℝ) ^ δ * ((N : ℝ) ^ (3 * δ) * B_next (z_ch k)) ^ 2) :
    let vavg : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N,
      (minorResolvent (H ω) ∅ z i i -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) z)
    (∀ i : Fin N,
      ‖minorResolvent (H ω) ∅ z i i -
          resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
        (N : ℝ) ^ ε * B_next z) ∧
    (∀ i j : Fin N, i ≠ j →
      ‖minorResolvent (H ω) ∅ z i j‖ ≤ (N : ℝ) ^ ε * B_next z) ∧
    ‖vavg‖ ≤ 5 * (N : ℝ) ^ (ε / 2) * B_next z ∧
    (4 * (N : ℝ) ^ (ε / 2) * B_next z ≤ ‖semicircleStabilityDenom 0 1 z‖ →
      ‖vavg‖ ≤ 2 * ((N : ℝ) ^ (ε / 2) * B_next z) ^ 2 /
        ‖semicircleStabilityDenom 0 1 z‖) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN_ge256 : (256 : ℝ) ≤ N := by exact_mod_cast hN256
  have him_lo (k : Fin (M + 1)) : (N : ℝ)⁻¹ ≤ (z_ch k).im := by
    have h1 := (mem_localLawDomain_iff.mp (hz_dom k)).2.1
    have h2 : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(1 : ℝ) + τ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    exact h2.trans h1
  have him_pos (k : Fin (M + 1)) : 0 < (z_ch k).im := lt_of_lt_of_le (by positivity) (him_lo k)
  have hz_dom0 := mem_localLawDomain_iff.mp (hz_dom (Fin.last M))
  have hE_nn : 0 ≤ E_max := (abs_nonneg _).trans hz_dom0.1
  have hη_nn : 0 ≤ η_max := (him_pos (Fin.last M)).le.trans hz_dom0.2.2
  have hpt (k : Fin (M + 1)) := strong_pass_pointwise hW hN1 hδ0 hN_lo (hz_dom k)
    (hB_curr_nn _ (hz_dom k)) (hB_lo _ (hz_dom k)) (hB_curr_hi _ (hz_dom k))
    (hB_step _ (hz_dom k)) hsmall_prior hconst_off (hinvN_Φ _ (hz_dom k)) (hΦ_le1 _ (hz_dom k))
    ω (hG1 k) (hG2 k) hG3 (hG4 k) (hG5 k)
  let D : Fin (M + 1) → ℂ := fun k ↦ semicircleStabilityDenom 0 1 (z_ch k)
  let wv : Fin (M + 1) → ℂ := fun k ↦
    (N : ℂ)⁻¹ * ∑ i : Fin N,
      (minorResolvent (H ω) ∅ (z_ch k) i i -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch k))
  let rv : Fin (M + 1) → ℂ := fun k ↦ D k * wv k + wv k ^ 2
  let R : Fin (M + 1) → ℝ := fun k ↦ ((N : ℝ) ^ (ε / 2) * B_next (z_ch k)) ^ 2
  let δch : Fin (M + 1) → ℝ := fun _ ↦ 2 / (N : ℝ)
  have hBn_nn (k : Fin (M + 1)) : 0 ≤ B_next (z_ch k) :=
    (localLawControl_nonneg (him_pos k).le).trans (hB_lo _ (hz_dom k))
  have hD_ge (k : Fin (M + 1)) : Real.sqrt (z_ch k).im ≤ ‖D k‖ :=
    (Real.sqrt_le_sqrt (by linarith [abs_nonneg (|(z_ch k).re| - 2)])).trans
      (sqrt_edgeDist_add_im_le_norm_semicircleStabilityDenom (him_pos k))
  have hD_pos (k : Fin (M + 1)) : 0 < ‖D k‖ :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (him_pos k)) (hD_ge k)
  have hD_anti (k : Fin M) : ‖D k.succ‖ ≤ ‖D k.castSucc‖ := by
    have hre1 : z_ch k.succ = (z.re : ℂ) + ((z_ch k.succ).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre_ch]
    have hre2 : z_ch k.castSucc = (z.re : ℂ) + ((z_ch k.castSucc).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre_ch]
    dsimp only [D]; rw [hre1, hre2]
    exact iso_norm_scStabDenom_mono_im z.re (him_pos k.succ) (him_anti k)
  have hR_mono (k : Fin M) : R k.castSucc ≤ R k.succ := by
    dsimp only [R]
    refine pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg hN_pos.le _) (hBn_nn _))
      (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hN_pos.le _)) 2
    have hre1 : z_ch k.succ = (z.re : ℂ) + ((z_ch k.succ).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre_ch]
    have hre2 : z_ch k.castSucc = (z.re : ℂ) + ((z_ch k.castSucc).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre_ch]
    rw [hre1, hre2]
    exact hB_next_anti z.re (z_ch k.succ).im (z_ch k.castSucc).im (him_pos k.succ) (him_anti k)
      (hre1 ▸ hz_dom k.succ) (hre2 ▸ hz_dom k.castSucc)
  have hr_bd (k : Fin (M + 1)) : ‖rv k‖ ≤ R k := by
    have h2 := ((hpt k).2.2.2.2 (hG6 k)).2
    have hCr_mul :
        (2 * (1 + 2 * c₂ + c₂ / (2 * (1 + E_max + η_max))⁻¹) + 6 * c₃ +
          (40 / c₁) * (2 + 80 / c₁) *
            (1 + 2 * c₂ + c₂ / (2 * (1 + E_max + η_max))⁻¹ + c₃) ^ 2) *
          (N : ℝ) ^ δ * ((N : ℝ) ^ (3 * δ) * B_next (z_ch k)) ^ 2 ≤ R k := by
      dsimp only [R]
      rw [mul_pow, mul_pow]
      set Cr : ℝ := 2 * (1 + 2 * c₂ + c₂ / (2 * (1 + E_max + η_max))⁻¹) + 6 * c₃ +
        (40 / c₁) * (2 + 80 / c₁) *
          (1 + 2 * c₂ + c₂ / (2 * (1 + E_max + η_max))⁻¹ + c₃) ^ 2
      have hpow6 : ((N : ℝ) ^ (3 * δ)) ^ 2 = (N : ℝ) ^ (6 * δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
      have hpow1 : (N : ℝ) ^ δ * (N : ℝ) ^ (6 * δ) = (N : ℝ) ^ (7 * δ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      have hpow2 : ((N : ℝ) ^ (ε / 2)) ^ 2 = (N : ℝ) ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
      rw [hpow6, hpow2]
      calc Cr * (N : ℝ) ^ δ * ((N : ℝ) ^ (6 * δ) * B_next (z_ch k) ^ 2)
          = (Cr * ((N : ℝ) ^ δ * (N : ℝ) ^ (6 * δ))) * B_next (z_ch k) ^ 2 := by ring
        _ = (Cr * (N : ℝ) ^ (7 * δ)) * B_next (z_ch k) ^ 2 := by rw [hpow1]
        _ ≤ ((N : ℝ) ^ δ * (N : ℝ) ^ (7 * δ)) * B_next (z_ch k) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCr_le (Real.rpow_nonneg hN_pos.le _)) (sq_nonneg _)
        _ = (N : ℝ) ^ (8 * δ) * B_next (z_ch k) ^ 2 := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
        _ ≤ (N : ℝ) ^ ε * B_next (z_ch k) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) (sq_nonneg _)
    exact h2.trans hCr_mul
  have hjump (k : Fin M) : ‖wv k.succ - wv k.castSucc‖ ≤ δch k.succ := by
    have hdiff_z : ‖z_ch k.succ - z_ch k.castSucc‖ ≤ ((N : ℝ) ^ 3)⁻¹ := by
      have hsub : z_ch k.succ - z_ch k.castSucc =
          (((z_ch k.succ).im - (z_ch k.castSucc).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hre_ch]
      rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (him_anti k))]
      linarith [him_step k]
    have hterm (i : Fin N) :
        ‖(minorResolvent (H ω) ∅ (z_ch k.succ) i i -
            resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch k.succ)) -
          (minorResolvent (H ω) ∅ (z_ch k.castSucc) i i -
            resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch k.castSucc))‖ ≤
          2 / (N : ℝ) := by
      have hrearr :
          (minorResolvent (H ω) ∅ (z_ch k.succ) i i -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch k.succ)) -
            (minorResolvent (H ω) ∅ (z_ch k.castSucc) i i -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch k.castSucc)) =
          (minorResolvent (H ω) ∅ (z_ch k.succ) i i -
              minorResolvent (H ω) ∅ (z_ch k.castSucc) i i) -
            (resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch k.succ) -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch k.castSucc)) := by
        ring
      rw [hrearr]
      have hG := norm_minorResolvent_apply_sub_le (hW.isHermitian ω) ∅
        (him_pos k.succ).ne' (him_pos k.castSucc).ne' i i
      rw [abs_of_pos (him_pos k.succ), abs_of_pos (him_pos k.castSucc)] at hG
      have hinv1 : ((z_ch k.succ).im)⁻¹ ≤ (N : ℝ) := by
        simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hN_pos) (him_lo k.succ)
      have hinv2 : ((z_ch k.castSucc).im)⁻¹ ≤ (N : ℝ) := by
        simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hN_pos) (him_lo k.castSucc)
      have hG_le : ‖minorResolvent (H ω) ∅ (z_ch k.succ) i i -
            minorResolvent (H ω) ∅ (z_ch k.castSucc) i i‖ ≤ 1 / (N : ℝ) := by
        calc _ ≤ (N : ℝ) * ((N : ℝ) ^ 3)⁻¹ * (N : ℝ) :=
              hG.trans (mul_le_mul (mul_le_mul hinv1 hdiff_z (norm_nonneg _) hN_pos.le)
                hinv2 (inv_nonneg.mpr (him_pos k.castSucc).le) (by positivity))
          _ = 1 / (N : ℝ) := by field_simp [hN_pos.ne']
      have hm := norm_resolventTransform_semicircleReal_sub_le (him_pos k.succ) (him_pos k.castSucc)
      have hm_le : ‖resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch k.succ) -
            resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch k.castSucc)‖ ≤
          1 / (N : ℝ) := by
        calc _ ≤ ((N : ℝ) ^ 3)⁻¹ / (z_ch k.succ).im :=
              hm.trans (div_le_div_of_nonneg_right hdiff_z (him_pos k.succ).le)
          _ = ((N : ℝ) ^ 3)⁻¹ * ((z_ch k.succ).im)⁻¹ := div_eq_mul_inv _ _
          _ ≤ ((N : ℝ) ^ 3)⁻¹ * (N : ℝ) :=
              mul_le_mul_of_nonneg_left hinv1 (by positivity)
          _ = 1 / (N : ℝ) ^ 2 := by field_simp [hN_pos.ne']
          _ ≤ 1 / (N : ℝ) := by
              rw [one_div, one_div]
              exact inv_anti₀ hN_pos (by nlinarith)
      have htri := norm_sub_le
        (minorResolvent (H ω) ∅ (z_ch k.succ) i i -
          minorResolvent (H ω) ∅ (z_ch k.castSucc) i i)
        (resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch k.succ) -
          resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch k.castSucc))
      calc _ ≤ 1 / (N : ℝ) + 1 / (N : ℝ) := htri.trans (add_le_add hG_le hm_le)
        _ = 2 / (N : ℝ) := by ring
    have hdiff_w : wv k.succ - wv k.castSucc =
        (N : ℂ)⁻¹ * ∑ i : Fin N,
          ((minorResolvent (H ω) ∅ (z_ch k.succ) i i -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch k.succ)) -
            (minorResolvent (H ω) ∅ (z_ch k.castSucc) i i -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch k.castSucc))) := by
      dsimp only [wv]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff_w, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, _‖
        ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, (2 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)) (by positivity)
      _ = δch k.succ := by
          dsimp only [δch]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hδ_step (k : Fin M) : δch k.succ ≤ ‖D k.succ‖ / 8 := by
    dsimp only [δch]
    have hrt : (16 : ℝ) ≤ Real.sqrt N := by
      have hsq : (16 : ℝ) ^ 2 ≤ (Real.sqrt N) ^ 2 := by
        rw [Real.sq_sqrt hN_pos.le]; norm_num; linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq
    have hD_sqrt : (Real.sqrt N)⁻¹ ≤ ‖D k.succ‖ := by
      calc (Real.sqrt N)⁻¹ = Real.sqrt (N : ℝ)⁻¹ := (Real.sqrt_inv _).symm
        _ ≤ Real.sqrt (z_ch k.succ).im := Real.sqrt_le_sqrt (him_lo k.succ)
        _ ≤ ‖D k.succ‖ := hD_ge k.succ
    have h1 : 2 / (N : ℝ) ≤ (Real.sqrt N)⁻¹ / 8 := by
      have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
      rw [div_le_div_iff₀ hN_pos (by norm_num)]
      have hmul : (Real.sqrt N)⁻¹ * (N : ℝ) = Real.sqrt N := by
        calc (Real.sqrt N)⁻¹ * (N : ℝ)
            = (Real.sqrt N)⁻¹ * (Real.sqrt N * Real.sqrt N) := by
              rw [Real.mul_self_sqrt hN_pos.le]
          _ = Real.sqrt N := by field_simp [hspos.ne']
      linarith
    linarith
  have hbase : ‖wv 0‖ ≤ ‖D 0‖ / 2 := by
    have hD0 : (4 : ℝ) ≤ ‖D 0‖ := by
      calc (4 : ℝ) = Real.sqrt ((4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 16 := by norm_num
        _ ≤ Real.sqrt (z_ch 0).im := Real.sqrt_le_sqrt him0
        _ ≤ ‖D 0‖ := hD_ge 0
    have hw0_term (i : Fin N) :
        ‖minorResolvent (H ω) ∅ (z_ch 0) i i -
          resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch 0)‖ ≤ 1 := by
      have h1 := norm_minorResolvent_apply_le (hW.isHermitian ω) ∅ (him_pos 0).ne' i i
      have h2 := norm_resolventTransform_semicircleReal_le_inv_im (him_pos 0)
      rw [abs_of_pos (him_pos 0)] at h1
      have hinv : ((z_ch 0).im)⁻¹ ≤ 1 / 16 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) him0
      have htri := norm_sub_le (minorResolvent (H ω) ∅ (z_ch 0) i i)
        (resolventTransform (TauCeti.Probability.semicircleReal 0 1) (z_ch 0))
      linarith
    have hw0 : ‖wv 0‖ ≤ 1 := by
      dsimp only [wv]; rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, _‖
          ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hw0_term i)) (by positivity)
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hN_pos.ne']
    linarith
  have hchain := quadratic_chain_induction D wv rv R δch (fun k ↦ sq_nonneg _) hR_mono hD_pos
    hD_anti (fun _ ↦ rfl) hr_bd hjump hδ_step hbase (Fin.last M)
  have hsqrtR : Real.sqrt (R (Fin.last M)) = (N : ℝ) ^ (ε / 2) * B_next z := by
    dsimp only [R]; rw [hz_last]
    exact Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hN_pos.le _) (hz_last ▸ hBn_nn (Fin.last M)))
  have hwv_last : wv (Fin.last M) = (N : ℂ)⁻¹ * ∑ i : Fin N,
      (minorResolvent (H ω) ∅ z i i -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) z) := by
    dsimp only [wv]; rw [hz_last]
  have hD_last : D (Fin.last M) = semicircleStabilityDenom 0 1 z := by dsimp only [D]; rw [hz_last]
  have hR_last : R (Fin.last M) = ((N : ℝ) ^ (ε / 2) * B_next z) ^ 2 := by
    dsimp only [R]; rw [hz_last]
  rw [hsqrtR, hwv_last, hD_last, hR_last] at hchain
  have hpt_last := hpt (Fin.last M)
  rw [hz_last] at hpt_last
  have hG6_last := hG6 (Fin.last M)
  rw [hz_last] at hG6_last
  have hBn_z_nn : 0 ≤ B_next z := hz_last ▸ hBn_nn (Fin.last M)
  have h3δ_le_ε2 : (N : ℝ) ^ (3 * δ) ≤ (N : ℝ) ^ (ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have h3δ_le_ε : (N : ℝ) ^ (3 * δ) ≤ (N : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hpow_half : (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) = (N : ℝ) ^ ε := by
    rw [← Real.rpow_add hN_pos]; congr 1; ring
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, by simpa [mul_assoc] using hchain.1,
    fun hbig ↦ hchain.2 (by simpa [mul_assoc] using hbig)⟩
  · have hy := (hpt_last.2.2.2.2 hG6_last).1 i
    have htri :
        ‖minorResolvent (H ω) ∅ z i i -
            resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
        ‖minorResolvent (H ω) ∅ z i i -
          (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z +
            (N : ℂ)⁻¹ * ∑ j : Fin N,
              (minorResolvent (H ω) ∅ z j j -
                resolventTransform (TauCeti.Probability.semicircleReal 0 1) z))‖ +
        ‖(N : ℂ)⁻¹ * ∑ j : Fin N,
          (minorResolvent (H ω) ∅ z j j -
            resolventTransform (TauCeti.Probability.semicircleReal 0 1) z)‖ := by
      have hrew :
          minorResolvent (H ω) ∅ z i i -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) z =
          (minorResolvent (H ω) ∅ z i i -
            (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z +
              (N : ℂ)⁻¹ * ∑ j : Fin N,
                (minorResolvent (H ω) ∅ z j j -
                  resolventTransform (TauCeti.Probability.semicircleReal 0 1) z))) +
          ((N : ℂ)⁻¹ * ∑ j : Fin N,
            (minorResolvent (H ω) ∅ z j j -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) z)) := by
        ring
      rw [hrew]
      exact norm_add_le _ _
    have hc_pos : 0 < 40 / c₁ * (1 + 2 * c₂ + c₂ / (2 * (1 + E_max + η_max))⁻¹ + c₃) := by
      have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
      have hc₁ := hWd.1
      have hc₂ := le_trans hc₁.le hWd.2.1
      have hc₃ := hWd.2.2.1
      positivity
    have hy' : 40 / c₁ * (1 + 2 * c₂ + c₂ / (2 * (1 + E_max + η_max))⁻¹ + c₃) *
          ((N : ℝ) ^ (3 * δ) * B_next z) ≤
        40 / c₁ * (1 + 2 * c₂ + c₂ / (2 * (1 + E_max + η_max))⁻¹ + c₃) *
          ((N : ℝ) ^ (ε / 2) * B_next z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3δ_le_ε2 hBn_z_nn) hc_pos.le
    calc ‖minorResolvent (H ω) ∅ z i i -
            resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖
        ≤ (40 / c₁ * (1 + 2 * c₂ + c₂ / (2 * (1 + E_max + η_max))⁻¹ + c₃) + 5) *
            ((N : ℝ) ^ (ε / 2) * B_next z) := by linarith [hchain.1]
      _ ≤ (N : ℝ) ^ (ε / 2) * ((N : ℝ) ^ (ε / 2) * B_next z) :=
          mul_le_mul_of_nonneg_right hCy_le (mul_nonneg (Real.rpow_nonneg hN_pos.le _) hBn_z_nn)
      _ = (N : ℝ) ^ ε * B_next z := by rw [← mul_assoc, hpow_half]
  · exact (hpt_last.2.2.1 i j hij).trans (mul_le_mul_of_nonneg_right h3δ_le_ε hBn_z_nn)

end BootstrapPass

end PaperLib.Probability
