module

public import PaperLib.Probability.RandomMatrixUniversality.BulkCorrelation
public import PaperLib.Probability.RandomMatrixUniversality.GoeRescaledKernel

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Generating-Function Fredholm Determinant and Polarization for Bulk GOE

This module develops the generating-function Fredholm determinant, Rademacher--Walsh polarization,
and analytic square-root identification for `k`-point empirical bulk correlations of `GOE(N)` on
tensor-product observables `∏ r, φ r (x r)`:
1. Affine rescaling and diagonal gauge conjugation
   (`integral_goe_one_add_sq_eq_rescaledFredholmDet`) equating the squared GOE generating function
   `E_{GOE(N)}[∏ j, (1 + ψ(N ρ_sc(u) (λ_j - u)))]^2` with a `2 × 2` block Fredholm determinant
   on `Ioc (-R) R × Fin 2` using `(rescaledGoeS, rescaledGoeD, rescaledGoeI)`.
2. Exact 1-D Rademacher--Walsh polarization (`inv_factorial_mul_iteratedDeriv_goePolAvg` and
   `inv_factorial_mul_iteratedDeriv_goeGenAvgZ`) extracting the `k`-point correlation
   `∫ g, empiricalCorrelationSum (GOE N g) k u (ρ_sc u) (fun x ↦ ∏ r, φ r (x r))` as
   `(k!)⁻¹ * iteratedDeriv k (goeGenAvgZ N k u φ) 0`.
3. Complex analytic Fredholm extensions `rademacherFredholmC` and `sineFredholmC` on `ball 0 2`,
   the holomorphic square identity `goeGenZ_sq_eq_rademacherFredholmC`, the small-kernel bound
   `norm_measureFredholmDetC_sub_one_le`, and the square-root identification
   `goeGenZ_eq_exp_half_log_of_norm_sub_one_lt` on any disk `ball 0 r₀` where
   `‖rademacherFredholmC - 1‖ < 1 / 2`.
-/

@[expose] public section
noncomputable section

open Complex Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix

namespace ProbabilityTheory

private lemma measurable_gaussianEnsemble_one_apply (N : ℕ) (i j : Fin N) :
    Measurable fun g : Fin N × Fin N → ℝ ↦ gaussianEnsemble 1 N g i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [gaussianEnsemble_apply_of_lt_of_eq_one _ rfl hij]; fun_prop
  · simp_rw [gaussianEnsemble_apply_self_of_eq_one _ rfl i]; fun_prop
  · simp_rw [gaussianEnsemble_apply_of_gt_of_eq_one _ rfl hji]; fun_prop

/-! ### Part 1: Affine rescaling and gauge conjugation for finite-`N` GOE Fredholm determinants -/

private lemma goeBulkCoord_mem_Ioc_iff {N : ℕ} {u R : ℝ} (hα : 0 < goeBulkAlpha N u) (y : ℝ) :
    goeBulkAlpha N u * (y - Real.sqrt ((N : ℝ) / 2) * u) ∈ Ioc (-R) R ↔
      y ∈ Ioc (goeBulkCoord N u (-R)) (goeBulkCoord N u R) := by
  simp only [mem_Ioc, goeBulkCoord_def]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have := div_lt_div_of_pos_right h1 hα
      rw [mul_div_cancel_left₀ _ hα.ne'] at this
      linarith
    · have := div_le_div_of_nonneg_right h2 hα.le
      rw [mul_div_cancel_left₀ _ hα.ne'] at this
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have := mul_lt_mul_of_pos_left (show -R / goeBulkAlpha N u < y - Real.sqrt ((N : ℝ) / 2) * u
        by linarith) hα
      rwa [mul_div_cancel₀ _ hα.ne'] at this
    · have := mul_le_mul_of_nonneg_left (show y - Real.sqrt ((N : ℝ) / 2) * u ≤ R / goeBulkAlpha N u
        by linarith) hα.le
      rwa [mul_div_cancel₀ _ hα.ne'] at this

private lemma goeBulkAlpha_mul_rescaled {N : ℕ} {u : ℝ} (hN : 1 ≤ N)
    (_hu : u ∈ Ioo (-2 : ℝ) 2) (μ : ℝ) :
    goeBulkAlpha N u * (Real.sqrt ((N : ℝ) / 2) * μ - Real.sqrt ((N : ℝ) / 2) * u) =
      (N : ℝ) * stdSemicircleDensity u * (μ - u) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsq : Real.sqrt (2 * (N : ℝ)) * Real.sqrt ((N : ℝ) / 2) = (N : ℝ) := by
    rw [← Real.sqrt_mul (by positivity), show 2 * (N : ℝ) * ((N : ℝ) / 2) = (N : ℝ) ^ 2 by ring,
      Real.sqrt_sq hN0]
  rw [goeBulkAlpha_def, ← mul_sub]
  calc Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u * (Real.sqrt ((N : ℝ) / 2) * (μ - u))
      = (Real.sqrt (2 * (N : ℝ)) * Real.sqrt ((N : ℝ) / 2)) *
          (stdSemicircleDensity u * (μ - u)) := by ring
    _ = (N : ℝ) * stdSemicircleDensity u * (μ - u) := by rw [hsq]; ring

private lemma map_affine_volume_restrict_Ioc {a b c α R : ℝ} (hα : 0 < α)
    (ha : a = c + (-R) / α) (hb : b = c + R / α) :
    let eReal : ℝ ≃ᵐ ℝ :=
      (MeasurableEquiv.mulLeft₀ α⁻¹ (inv_ne_zero hα.ne')).trans (MeasurableEquiv.addLeft c)
    Measure.map eReal (volume.restrict (Ioc (-R) R)) =
      ENNReal.ofReal α • volume.restrict (Ioc a b) := by
  intro eReal
  have he : ∀ s : ℝ, eReal s = c + α⁻¹ * s := fun _ ↦ rfl
  have hpre : eReal ⁻¹' Ioc a b = Ioc (-R) R := by
    ext s
    simp only [mem_preimage, mem_Ioc, he, ha, hb, div_eq_inv_mul]
    have hi : 0 < α⁻¹ := inv_pos.mpr hα
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨lt_of_mul_lt_mul_left (by linarith) hi.le,
        le_of_mul_le_mul_left (by linarith) hi⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have hmap : Measure.map eReal volume = ENNReal.ofReal α • volume := by
    have hcoe : (eReal : ℝ → ℝ) = (fun t ↦ c + t) ∘ (fun s ↦ α⁻¹ * s) := rfl
    have hmap1 : Measure.map (fun s : ℝ ↦ α⁻¹ * s) volume = ENNReal.ofReal α • volume := by
      rw [Real.map_volume_mul_left (inv_ne_zero hα.ne'), inv_inv, abs_of_pos hα]
    have hmap2 : Measure.map (fun t : ℝ ↦ c + t) (ENNReal.ofReal α • volume) =
        ENNReal.ofReal α • volume := by
      rw [Measure.map_smul, (MeasureTheory.measurePreserving_add_left volume c).map_eq]
      exact (measurable_const_add c).aemeasurable
    rw [hcoe, ← Measure.map_map (measurable_const_add c) (measurable_const_mul α⁻¹), hmap1, hmap2]
  ext S hS
  rw [Measure.map_apply eReal.measurable hS, Measure.restrict_apply (eReal.measurable hS),
    smul_apply, Measure.restrict_apply hS, smul_eq_mul, ← hpre, ← Set.preimage_inter,
    ← Measure.map_apply eReal.measurable (hS.inter measurableSet_Ioc), hmap, smul_apply,
    smul_eq_mul]

private lemma measurePreserving_twBlockMeasIoc_smul {a b c α R : ℝ} (hα : 0 < α)
    (ha : a = c + (-R) / α) (hb : b = c + R / α) :
    let eReal : ℝ ≃ᵐ ℝ :=
      (MeasurableEquiv.mulLeft₀ α⁻¹ (inv_ne_zero hα.ne')).trans (MeasurableEquiv.addLeft c)
    let e : ℝ × Fin 2 ≃ᵐ ℝ × Fin 2 := eReal.prodCongr (MeasurableEquiv.refl (Fin 2))
    Measure.map e (twBlockMeasIoc (-R) R) = ENNReal.ofReal α • twBlockMeasIoc a b := by
  intro eReal e
  rw [twBlockMeasIoc_def, twBlockMeasIoc_def]
  ext S hS
  rw [Measure.map_apply e.measurable hS, Measure.prod_apply (e.measurable hS),
    smul_apply, Measure.prod_apply hS, smul_eq_mul]
  have h1 : ∀ x : ℝ, (Measure.count : Measure (Fin 2)) (Prod.mk x ⁻¹' (e ⁻¹' S)) =
      (Measure.count : Measure (Fin 2)) (Prod.mk (eReal x) ⁻¹' S) := fun _ ↦ rfl
  simp_rw [h1]
  have hm_slice : Measurable (fun y : ℝ ↦
      (Measure.count : Measure (Fin 2)) (Prod.mk y ⁻¹' S)) := by
    have heq : (fun y : ℝ ↦ (Measure.count : Measure (Fin 2)) (Prod.mk y ⁻¹' S)) =
        fun y ↦ ∑ d : Fin 2, Set.indicator S (fun _ ↦ (1 : ENNReal)) (y, d) := by
      ext y
      have hsy : MeasurableSet (Prod.mk y ⁻¹' S) := (measurable_const.prodMk measurable_id) hS
      rw [Measure.count_apply hsy, Fin.sum_univ_two]
      by_cases h0 : (y, (0 : Fin 2)) ∈ S <;> by_cases h1' : (y, (1 : Fin 2)) ∈ S
      · have hs : Prod.mk y ⁻¹' S = Set.univ := by
          ext d; fin_cases d <;> simp [h0, h1']
        simp [hs, Set.indicator, h0, h1']; norm_num
      · have hs : Prod.mk y ⁻¹' S = {0} := by
          ext d; fin_cases d <;> simp [h0, h1']
        simp [hs, Set.indicator, h0, h1']
      · have hs : Prod.mk y ⁻¹' S = {1} := by
          ext d; fin_cases d <;> simp [h0, h1']
        simp [hs, Set.indicator, h0, h1']
      · have hs : Prod.mk y ⁻¹' S = ∅ := by
          ext d; fin_cases d <;> simp [h0, h1']
        simp [hs, Set.indicator, h0, h1']
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun d _ ↦ ?_
    exact (measurable_const.indicator hS).comp (measurable_id.prodMk measurable_const)
  rw [← lintegral_map hm_slice eReal.measurable,
    map_affine_volume_restrict_Ioc hα ha hb, lintegral_smul_measure, smul_eq_mul]

private lemma measureFredholmTerm_affine_rescaled {a b c α R : ℝ} (hα : 0 < α)
    (ha : a = c + (-R) / α) (hb : b = c + R / α)
    (K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ) (k : ℕ) :
    let e : (ℝ × Fin 2) → (ℝ × Fin 2) := fun p ↦ (c + α⁻¹ * p.1, p.2)
    measureFredholmTerm (twBlockMeasIoc a b) K k =
      (α⁻¹) ^ k * measureFredholmTerm (twBlockMeasIoc (-R) R) (fun p q ↦ K (e p) (e q)) k := by
  intro e
  let eReal : ℝ ≃ᵐ ℝ :=
    (MeasurableEquiv.mulLeft₀ α⁻¹ (inv_ne_zero hα.ne')).trans (MeasurableEquiv.addLeft c)
  let eMeas : ℝ × Fin 2 ≃ᵐ ℝ × Fin 2 := eReal.prodCongr (MeasurableEquiv.refl (Fin 2))
  let ePi : (Fin k → ℝ × Fin 2) ≃ᵐ (Fin k → ℝ × Fin 2) :=
    MeasurableEquiv.piCongrRight fun _ ↦ eMeas
  have h1 : Measure.map eMeas (twBlockMeasIoc (-R) R) =
      ENNReal.ofReal α • twBlockMeasIoc a b :=
    measurePreserving_twBlockMeasIoc_smul hα ha hb
  have hc_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have hc_neTop : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmap_pi_inv : Measure.pi (fun _ : Fin k ↦ twBlockMeasIoc a b) =
      ((ENNReal.ofReal α)⁻¹) ^ k •
        Measure.map ePi (Measure.pi fun _ : Fin k ↦ twBlockMeasIoc (-R) R) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.map_apply ePi.measurable (MeasurableSet.univ_pi hs),
      show ePi ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦ eMeas ⁻¹' s i from rfl, Measure.pi_pi]
    have hi : ∀ i : Fin k, twBlockMeasIoc (-R) R (eMeas ⁻¹' s i) =
        ENNReal.ofReal α * twBlockMeasIoc a b (s i) := fun i ↦ by
      rw [← Measure.map_apply eMeas.measurable (hs i), h1, smul_apply, smul_eq_mul]
    simp_rw [hi, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel hc_ne0 hc_neTop, one_pow, one_mul]
  have hmap_pi : Measure.map ePi (Measure.pi fun _ : Fin k ↦ twBlockMeasIoc (-R) R) =
      (ENNReal.ofReal α) ^ k • Measure.pi fun _ : Fin k ↦ twBlockMeasIoc a b := by
    rw [hmap_pi_inv, smul_smul, ← mul_pow, ENNReal.mul_inv_cancel hc_ne0 hc_neTop, one_pow,
      one_smul]
  rw [measureFredholmTerm_def, measureFredholmTerm_def]
  have hint :
      (∫ y : Fin k → ℝ × Fin 2, (Matrix.of fun i j : Fin k ↦ K (y i) (y j)).det
        ∂Measure.map ePi (Measure.pi fun _ : Fin k ↦ twBlockMeasIoc (-R) R)) =
      ∫ x : Fin k → ℝ × Fin 2, (Matrix.of fun i j : Fin k ↦ K (ePi x i) (ePi x j)).det
        ∂Measure.pi fun _ : Fin k ↦ twBlockMeasIoc (-R) R :=
    ePi.measurableEmbedding.integral_map _
  rw [hmap_pi, integral_smul_measure, smul_eq_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hα.le] at hint
  have hL : (fun x : Fin k → ℝ × Fin 2 ↦
      (Matrix.of fun i j : Fin k ↦ K (e (x i)) (e (x j))).det) =
      fun x ↦ (Matrix.of fun i j : Fin k ↦ K (ePi x i) (ePi x j)).det := by
    funext x; rfl
  rw [hL, ← hint, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα.ne', one_pow, one_mul]

/-- **Affine rescaling + gauge identity for the GOE generating function**: for any `N ≥ 1`,
bulk center `u ∈ (-2, 2)`, radius `R > 0`, and continuous `ψ : ℝ → ℝ` vanishing outside `(-R, R)`,
`(∫ g, ∏ j, (1 + ψ (N * ρ_sc(u) * (λ_j(g) - u))))^2` equals the `2 × 2` block Fredholm
determinant on `Ioc (-R) R × Fin 2` with kernel `(-ψ q.1) * blockKernel2 S_N D_N I_N`. -/
theorem integral_goe_one_add_sq_eq_rescaledFredholmDet {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ} (hu : u ∈ Ioo (-2 : ℝ) 2) {R : ℝ} (hR : 0 < R)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) {Cψ : ℝ} (hψ_bd : ∀ x, |ψ x| ≤ Cψ)
    (hψ_supp : ∀ x, x ∉ Ioo (-R) R → ψ x = 0) :
    (∫ g, (∏ i : Fin N, (1 + ψ ((N : ℝ) * stdSemicircleDensity u *
        ((TauCeti.Probability.isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i) - u)))) ∂(gaussianMatrixMeasure N)) ^ 2 =
      measureFredholmDet (twBlockMeasIoc (-R) R) (fun p q ↦ (-ψ q.1) *
        blockKernel2 (rescaledGoeS N u) (rescaledGoeD N u) (rescaledGoeI N u) p q) := by
  have hρ : 0 < stdSemicircleDensity u := stdSemicircleDensity_pos_iff.mpr hu
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set α : ℝ := goeBulkAlpha N u
  have hα : 0 < α := by simp only [α, goeBulkAlpha_def]; positivity
  set c : ℝ := Real.sqrt ((N : ℝ) / 2) * u
  set a : ℝ := goeBulkCoord N u (-R)
  set b : ℝ := goeBulkCoord N u R
  have hab : a < b := by
    simp only [a, b, goeBulkCoord_def]
    linarith [div_lt_div_of_pos_right (by linarith : -R < R) hα]
  let h : ℝ → ℝ := fun y ↦ -ψ (α * (y - c))
  have hh_cont : Continuous h :=
    (hψ_cont.comp (continuous_const.mul (continuous_id.sub continuous_const))).neg
  have hh_bd : ∀ y, |h y| ≤ Cψ := fun y ↦ by simpa [h, abs_neg] using hψ_bd _
  have hh_supp : ∀ y, y ∉ Ioc a b → h y = 0 := fun y hy ↦ by
    have hnot : α * (y - c) ∉ Ioo (-R) R := by
      intro hmem
      have hyIoc : y ∈ Ioc a b := (goeBulkCoord_mem_Ioc_iff hα y).mp (Ioo_subset_Ioc_self hmem)
      exact hy hyIoc
    simp [h, hψ_supp _ hnot]
  have h1mh : ∀ (g : Fin N × Fin N → ℝ) (i : Fin N),
      1 - h (Real.sqrt ((N : ℝ) / 2) *
        (TauCeti.Probability.isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)) =
      1 + ψ ((N : ℝ) * stdSemicircleDensity u *
        ((TauCeti.Probability.isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i) - u)) := fun g i ↦ by
    simp only [h, c, sub_neg_eq_add]
    rw [goeBulkAlpha_mul_rescaled hN hu]
  have hdet_orig :
      (∫ g, (∏ i : Fin N, (1 + ψ ((N : ℝ) * stdSemicircleDensity u *
          ((TauCeti.Probability.isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (finCongr (Fintype.card_fin N).symm i) - u)))) ∂(gaussianMatrixMeasure N)) ^ 2 =
        measureFredholmDet (twBlockMeasIoc a b) (fun p q ↦ h q.1 *
          blockKernel2 (goeKernelS N) (goeKernelD N) (goeKernelI N) p q) := by
    simp_rw [← h1mh]
    by_cases hE : Even N
    · obtain ⟨k, hk⟩ := hE
      cases k with
      | zero => simp at hk; omega
      | succ m =>
        have hN_eq : N = 2 * (m + 1) := by omega
        subst hN_eq
        have hS : goeKernelS (2 * (m + 1)) = goeHermiteS (m + 1) :=
          funext fun x ↦ funext fun y ↦ goeKernelS_even m x y
        have hD : goeKernelD (2 * (m + 1)) = goeHermiteD (m + 1) :=
          funext fun x ↦ funext fun y ↦ goeKernelD_even m x y
        have hI : goeKernelI (2 * (m + 1)) = goeHermiteI (m + 1) :=
          funext fun x ↦ funext fun y ↦ goeKernelI_even m x y
        rw [hS, hD, hI]
        exact integral_goe_one_sub_sq_even_eq_fredholmDet m hab hh_cont hh_bd hh_supp
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hE
      subst hm
      have hS : goeKernelS (2 * m + 1) = goeOddS m :=
        funext fun x ↦ funext fun y ↦ goeKernelS_odd m x y
      have hD : goeKernelD (2 * m + 1) = goeOddD m :=
        funext fun x ↦ funext fun y ↦ goeKernelD_odd m x y
      have hI : goeKernelI (2 * m + 1) = goeOddI m :=
        funext fun x ↦ funext fun y ↦ goeKernelI_odd m x y
      rw [hS, hD, hI]
      exact integral_goe_one_sub_sq_odd_eq_fredholmDet m hab hh_cont hh_bd hh_supp
  let Korig : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ :=
    fun p q ↦ h q.1 * blockKernel2 (goeKernelS N) (goeKernelD N) (goeKernelI N) p q
  let Kresc : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ :=
    fun p q ↦ (-ψ q.1) *
      blockKernel2 (rescaledGoeS N u) (rescaledGoeD N u) (rescaledGoeI N u) p q
  let e : (ℝ × Fin 2) → (ℝ × Fin 2) := fun p ↦ (c + α⁻¹ * p.1, p.2)
  let pgauge : (ℝ × Fin 2) → ℝ := fun p ↦ if p.2 = 0 then 1 else α⁻¹
  have hpg_ne : ∀ p, pgauge p ≠ 0 := fun p ↦ by
    dsimp only [pgauge]; split_ifs <;> [exact one_ne_zero; exact inv_ne_zero hα.ne']
  have ha_eq : a = c + (-R) / α := by simp only [a, c, goeBulkCoord_def, α]
  have hb_eq : b = c + R / α := by simp only [b, c, goeBulkCoord_def, α]
  have he_coord : ∀ s, c + α⁻¹ * s = goeBulkCoord N u s := fun s ↦ by
    simp only [c, goeBulkCoord_def, div_eq_inv_mul, α]
  have hker_eq : ∀ p q : ℝ × Fin 2,
      α⁻¹ * Korig (e p) (e q) = pgauge p * Kresc p q * (pgauge q)⁻¹ := fun ⟨s, d⟩ ⟨t, d'⟩ ↦ by
    have hq : h (c + α⁻¹ * t) = -ψ t := by
      simp only [h, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    simp only [Korig, Kresc, e, pgauge]
    rw [hq]
    simp only [he_coord]
    have hd : d = 0 ∨ d = 1 := by fin_cases d <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hd' : d' = 0 ∨ d' = 1 := by fin_cases d' <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl
    · simp only [blockKernel2_zero_zero, rescaledGoeS_def, ↓reduceIte, inv_one, α]
      field_simp [hα.ne']
    · simp only [blockKernel2_zero_one, rescaledGoeD_def, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, α]; field_simp [hα.ne']
    · simp only [blockKernel2_one_zero, rescaledGoeI_def, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, inv_one, α]; field_simp [hα.ne']
    · simp only [blockKernel2_one_one, rescaledGoeS_def, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, α]; field_simp [hα.ne']
  rw [hdet_orig, measureFredholmDet_def]
  have hterm_eq : ∀ k : ℕ, measureFredholmTerm (twBlockMeasIoc a b) Korig k =
      measureFredholmTerm (twBlockMeasIoc (-R) R)
        (fun p q ↦ pgauge p * Kresc p q * (pgauge q)⁻¹) k := fun k ↦ by
    rw [measureFredholmTerm_affine_rescaled hα ha_eq hb_eq Korig k,
      measureFredholmTerm_def, measureFredholmTerm_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hsmul :
        (Matrix.of fun i j : Fin k ↦ pgauge (x i) * Kresc (x i) (x j) * (pgauge (x j))⁻¹) =
        α⁻¹ • Matrix.of fun i j : Fin k ↦ Korig (e (x i)) (e (x j)) := by
      ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hker_eq]
    change α⁻¹ ^ k * (Matrix.of fun i j : Fin k ↦ Korig (e (x i)) (e (x j))).det =
      (Matrix.of fun i j : Fin k ↦ pgauge (x i) * Kresc (x i) (x j) * (pgauge (x j))⁻¹).det
    rw [hsmul, Matrix.det_smul, Fintype.card_fin]
  have htsum :
      (∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) *
          measureFredholmTerm (twBlockMeasIoc a b) Korig k) =
        ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) * measureFredholmTerm (twBlockMeasIoc (-R) R)
          (fun p q ↦ pgauge p * Kresc p q * (pgauge q)⁻¹) k :=
    tsum_congr fun k ↦ by rw [hterm_eq k]
  exact htsum.trans (by rw [← measureFredholmDet_def, measureFredholmDet_conj _ hpg_ne Kresc])

/-! ### Part 2: 1-D Rademacher--Walsh polarization and polynomial extraction -/

/-- Sign bit `±1` for Rademacher polarization. -/
def rademacherBit (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional expansion of `ProbabilityTheory.rademacherBit`. -/
theorem rademacherBit_def (b : Bool) :
    rademacherBit b = if b then 1 else -1 := rfl

@[simp] theorem rademacherBit_true : rademacherBit true = 1 := rfl

@[simp] theorem rademacherBit_false : rademacherBit false = -1 := rfl

/-- Product of Rademacher signs `∏ r, ε_r`. -/
def rademacherSign {k : ℕ} (s : Fin k → Bool) : ℝ :=
  ∏ r : Fin k, rademacherBit (s r)

/-- Definitional expansion of `ProbabilityTheory.rademacherSign`. -/
theorem rademacherSign_def {k : ℕ} (s : Fin k → Bool) :
    rademacherSign s = ∏ r : Fin k, rademacherBit (s r) := rfl

/-- Signed linear combination `∑ r, ε_r φ_r(x)`. -/
def rademacherComb {k : ℕ} (φ : Fin k → ℝ → ℝ) (s : Fin k → Bool) (x : ℝ) : ℝ :=
  ∑ r : Fin k, rademacherBit (s r) * φ r x

@[simp] theorem rademacherComb_zero (φ : Fin 0 → ℝ → ℝ) (s : Fin 0 → Bool) (x : ℝ) :
    rademacherComb φ s x = 0 := by
  simp [rademacherComb]

private lemma continuous_rademacherComb {k : ℕ} {φ : Fin k → ℝ → ℝ}
    (hφ : ∀ r, Continuous (φ r)) (s : Fin k → Bool) :
    Continuous (rademacherComb φ s) :=
  continuous_finsetSum _ fun r _ ↦ continuous_const.mul (hφ r)

private lemma abs_rademacherComb_le {k : ℕ} {φ : Fin k → ℝ → ℝ} {M : Fin k → ℝ}
    (hM : ∀ r x, |φ r x| ≤ M r) (s : Fin k → Bool) (x : ℝ) :
    |rademacherComb φ s x| ≤ ∑ r : Fin k, M r := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [abs_mul]
  have hb : |rademacherBit (s r)| = 1 := by cases s r <;> simp [rademacherBit]
  rw [hb, one_mul]; exact hM r x

private lemma rademacherComb_eq_zero_of_notMem {k : ℕ} {φ : Fin k → ℝ → ℝ} {R : ℝ}
    (hsupp : ∀ r x, x ∉ Ioo (-R) R → φ r x = 0) (s : Fin k → Bool)
    {x : ℝ} (hx : x ∉ Ioo (-R) R) : rademacherComb φ s x = 0 :=
  Finset.sum_eq_zero fun r _ ↦ by simp [hsupp r x hx]

/-- Complex generating polynomial `∏ j, (1 + z * ∑ r, ε_r φ_r(y_j))` for rescaled eigenvalues. -/
def goePointGenPoly {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (k : ℕ) (E ρ : ℝ) (φ : Fin k → ℝ → ℝ) (s : Fin k → Bool) (z : ℂ) : ℂ :=
  ∏ i : Fin N, (1 + z * (rademacherComb φ s ((N : ℝ) * ρ *
    (hA.eigenvalues₀ ((i : Fin N).cast (Fintype.card_fin N).symm) - E)) : ℂ))

/-- Rademacher-averaged generating polynomial `2^{-k} ∑ s, (∏ r, ε_r) * P_A(s, z)`. -/
def goePolAvg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (k : ℕ) (E ρ : ℝ) (φ : Fin k → ℝ → ℝ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool, (rademacherSign s : ℂ) * goePointGenPoly A hA k E ρ φ s z

/-- Expectation of `goePointGenPoly` over `GOE(N)`. -/
def goeGenZ (N k : ℕ) (u : ℝ) (φ : Fin k → ℝ → ℝ) (s : Fin k → Bool) (z : ℂ) : ℂ :=
  ∫ g, goePointGenPoly (gaussianEnsemble 1 N g) (isHermitian_gaussianEnsemble 1 N g)
    k u (stdSemicircleDensity u) φ s z ∂(gaussianMatrixMeasure N)

/-- Rademacher average of `goeGenZ`. -/
def goeGenAvgZ (N k : ℕ) (u : ℝ) (φ : Fin k → ℝ → ℝ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool, (rademacherSign s : ℂ) * goeGenZ N k u φ s z

/-- Definitional expansion of `ProbabilityTheory.goeGenAvgZ`. -/
theorem goeGenAvgZ_def (N k : ℕ) (u : ℝ) (φ : Fin k → ℝ → ℝ) (z : ℂ) :
    goeGenAvgZ N k u φ z =
      (2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool, (rademacherSign s : ℂ) * goeGenZ N k u φ s z := rfl

private lemma rademacher_orthogonality {k : ℕ} (e : Fin k → ℕ) :
    (2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool,
      ((rademacherSign s : ℂ) * ∏ r : Fin k, (rademacherBit (s r) : ℂ) ^ (e r)) =
      if ∀ r : Fin k, Even (1 + e r) then 1 else 0 := by
  have hterm : ∀ s : Fin k → Bool,
      (rademacherSign s : ℂ) * ∏ r : Fin k, (rademacherBit (s r) : ℂ) ^ (e r) =
      ∏ r : Fin k, (rademacherBit (s r) : ℂ) ^ (1 + e r) := fun s ↦ by
    rw [rademacherSign, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [pow_add, pow_one]
  simp_rw [hterm]
  have hsum_prod : (∑ s : Fin k → Bool, ∏ r : Fin k, (rademacherBit (s r) : ℂ) ^ (1 + e r)) =
      ∏ r : Fin k, ∑ b : Bool, (rademacherBit b : ℂ) ^ (1 + e r) :=
    (Fintype.prod_sum (fun r b ↦ (rademacherBit b : ℂ) ^ (1 + e r))).symm
  rw [hsum_prod]
  have hrow : ∀ r : Fin k, ∑ b : Bool, (rademacherBit b : ℂ) ^ (1 + e r) =
      if Even (1 + e r) then (2 : ℂ) else 0 := fun r ↦ by
    rw [Fintype.sum_bool]
    simp only [rademacherBit, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_one,
      Complex.ofReal_neg, one_pow]
    rcases Nat.even_or_odd (1 + e r) with hev | hodd
    · simp [hev, hev.neg_pow]; norm_num
    · simp [Nat.not_even_iff_odd.mpr hodd, hodd.neg_pow]
  simp_rw [hrow]
  by_cases hall : ∀ r : Fin k, Even (1 + e r)
  · simp only [hall, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_pow]; norm_num
  · simp only [hall, ↓reduceIte]
    push Not at hall; obtain ⟨r₀, hr₀⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀]), mul_zero]

private lemma rademacher_walsh_subset {k N : ℕ} {S : Finset (Fin N)} (hSk : S.card = k)
    (y : Fin N → ℝ) (φ : Fin k → ℝ → ℝ) :
    (2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool, (rademacherSign s : ℂ) *
        (∏ i ∈ S, (rademacherComb φ s (y i) : ℂ)) =
      ∑ f : S ≃ Fin k, ∏ i : S, (φ (f i) (y i.1) : ℂ) := by
  have hexp : ∀ s : Fin k → Bool,
      ∏ i ∈ S, (rademacherComb φ s (y i) : ℂ) =
      ∑ f : S → Fin k, (∏ i : S, (rademacherBit (s (f i)) : ℂ)) *
        (∏ i : S, (φ (f i) (y i.1) : ℂ)) := fun s ↦ by
    rw [← Finset.prod_coe_sort S (fun i ↦ (rademacherComb φ s (y i) : ℂ))]
    simp only [rademacherComb, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Fintype.prod_sum (fun (i : S) (r : Fin k) ↦ (rademacherBit (s r) : ℂ) * (φ r (y i.1) : ℂ))]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hfib : ∀ f : S → Fin k,
      ∑ s : Fin k → Bool, (2 : ℂ)⁻¹ ^ k * ((rademacherSign s : ℂ) *
          ((∏ i : S, (rademacherBit (s (f i)) : ℂ)) * (∏ i : S, (φ (f i) (y i.1) : ℂ)))) =
        if Function.Bijective f then ∏ i : S, (φ (f i) (y i.1) : ℂ) else 0 := fun f ↦ by
    let e : Fin k → ℕ := fun r ↦ (Finset.univ.filter fun i : S ↦ f i = r).card
    have hpow : ∀ s : Fin k → Bool,
        ∏ i : S, (rademacherBit (s (f i)) : ℂ) =
        ∏ r : Fin k, (rademacherBit (s r) : ℂ) ^ (e r) := fun s ↦ by
      rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := f)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hc : ∀ i ∈ Finset.univ.filter (fun i : S ↦ f i = r),
          (rademacherBit (s (f i)) : ℂ) = (rademacherBit (s r) : ℂ) := fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
    have hrew : ∑ s : Fin k → Bool, (2 : ℂ)⁻¹ ^ k * ((rademacherSign s : ℂ) *
          ((∏ i : S, (rademacherBit (s (f i)) : ℂ)) * (∏ i : S, (φ (f i) (y i.1) : ℂ)))) =
        ((2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool,
          (rademacherSign s : ℂ) * ∏ r : Fin k, (rademacherBit (s r) : ℂ) ^ (e r)) *
        (∏ i : S, (φ (f i) (y i.1) : ℂ)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hpow s]; ring
    rw [hrew, rademacher_orthogonality e]
    have hbij_iff : (∀ r : Fin k, Even (1 + e r)) ↔ Function.Bijective f := by
      constructor
      · intro hev
        have hpos : ∀ r : Fin k, 1 ≤ e r := fun r ↦ by
          by_contra h0
          have he0 : e r = 0 := by omega
          have h1 : Even 1 := by simpa [he0] using hev r
          exact Nat.not_even_one h1
        have hsum_e : ∑ r : Fin k, e r = k := by
          have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
            (f := f) (fun _ _ ↦ Finset.mem_univ _)
          simpa [e, Fintype.card_coe, hSk] using this.symm
        have he1 : ∀ r : Fin k, e r = 1 := fun r ↦ by
          by_contra hne
          have hpos_r : 1 ≤ e r := hpos r
          have hge2 : 2 ≤ e r := by omega
          have hrest : k - 1 ≤ ∑ r' ∈ Finset.univ.erase r, e r' := by
            calc k - 1 = ∑ _r' ∈ Finset.univ.erase r, (1 : ℕ) := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
                    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
              _ ≤ ∑ r' ∈ Finset.univ.erase r, e r' := Finset.sum_le_sum fun r' _ ↦ hpos r'
          have hadd : k = e r + ∑ r' ∈ Finset.univ.erase r, e r' := by
            calc k = ∑ r' : Fin k, e r' := hsum_e.symm
              _ = e r + ∑ r' ∈ Finset.univ.erase r, e r' :=
                (Finset.add_sum_erase (Finset.univ : Finset (Fin k)) e (Finset.mem_univ r)).symm
          omega
        refine ⟨fun a b hab ↦ ?_, fun r ↦ ?_⟩
        · have hcard : (Finset.univ.filter fun i : S ↦ f i = f a).card = 1 := he1 (f a)
          obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
          have ha : a ∈ ({c} : Finset S) := hc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hb : b ∈ ({c} : Finset S) :=
            hc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        · have hne : (Finset.univ.filter fun i : S ↦ f i = r).Nonempty := by
            rw [← Finset.card_pos]
            change 0 < e r
            rw [he1 r]; exact Nat.one_pos
          obtain ⟨i, hi⟩ := hne
          exact ⟨i, (Finset.mem_filter.mp hi).2⟩
      · intro hbij r
        have he1 : e r = 1 := by
          rw [Finset.card_eq_one]
          obtain ⟨i₀, hi₀⟩ := hbij.2 r
          refine ⟨i₀, Finset.ext fun i ↦ ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ hbij.1 (h.trans hi₀.symm), fun h ↦ h ▸ hi₀⟩
        rw [he1]; exact ⟨1, rfl⟩
    simp only [hbij_iff]
    by_cases h : Function.Bijective f <;> simp
  simp_rw [hfib, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun (e : S ≃ Fin k) _ ↦ (e : S → Fin k))
    (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.bijective⟩)
    (fun e₁ _ e₂ _ h ↦ Equiv.ext (congrFun h))
    (fun f hf ↦ ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- Exact Rademacher--Walsh coefficient identity for any Hermitian `N × N` matrix `A`:
`(k!)⁻¹ * (iteratedDeriv k (goePolAvg A hA k E ρ φ) 0) =`
`(empiricalCorrelationSum A hA k E ρ (∏ φ_r) : ℂ)`. -/
theorem inv_factorial_mul_iteratedDeriv_goePolAvg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (k : ℕ) (E ρ : ℝ) (φ : Fin k → ℝ → ℝ) :
    ((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k (goePolAvg A hA k E ρ φ) 0 =
      (empiricalCorrelationSum A hA k E ρ (fun x ↦ ∏ r : Fin k, φ r (x r)) : ℂ) := by
  let y : Fin N → ℝ := fun i ↦
    (N : ℝ) * ρ * (hA.eigenvalues₀ (i.cast (Fintype.card_fin N).symm) - E)
  let c : Finset (Fin N) → ℂ := fun S ↦
    (2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool, (rademacherSign s : ℂ) *
      ∏ i ∈ S, (rademacherComb φ s (y i) : ℂ)
  have hpoly : ∀ z : ℂ,
      goePolAvg A hA k E ρ φ z = ∑ S : Finset (Fin N), c S * z ^ S.card := fun z ↦ by
    rw [goePolAvg]
    have hprod : ∀ s : Fin k → Bool,
        goePointGenPoly A hA k E ρ φ s z =
        ∑ S : Finset (Fin N), (∏ i ∈ S, (rademacherComb φ s (y i) : ℂ)) * z ^ S.card := fun s ↦ by
      rw [goePointGenPoly]
      simp_rw [add_comm (1 : ℂ), Finset.prod_add _ _ (Finset.univ : Finset (Fin N)),
        Finset.powerset_univ]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib,
        Finset.prod_const, y]
      ring
    simp_rw [hprod, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [c, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have heq_fun : goePolAvg A hA k E ρ φ = fun z ↦ ∑ S : Finset (Fin N), c S * z ^ S.card :=
    funext hpoly
  rw [heq_fun]
  have hcd : ∀ S ∈ (Finset.univ : Finset (Finset (Fin N))),
      ContDiffAt ℂ k (fun z : ℂ ↦ c S * z ^ S.card) 0 := fun S _ ↦
    contDiffAt_const.mul ((contDiffAt_id.pow S.card))
  rw [iteratedDeriv_fun_sum hcd]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  have hfilt : (∑ S : Finset (Fin N),
      c S * ((if k = S.card then S.card.factorial else 0 : ℕ) : ℂ)) =
      (k.factorial : ℂ) * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
        c S := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hSk : S.card = k
    · simp [hSk]; ring
    · simp [hSk, ne_comm.mp hSk]
  rw [hfilt, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), Complex.ofReal_one, one_mul]
  have hsum_k : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k), c S =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
        ∑ f : S ≃ Fin k, ∏ i : S, (φ (f i) (y i.1) : ℂ) :=
    Finset.sum_congr rfl fun S hS ↦ rademacher_walsh_subset (Finset.mem_filter.mp hS).2 y φ
  rw [hsum_k, empiricalCorrelationSum_def, Complex.ofReal_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦
      ⟨fun r ↦ (p.2.symm r).1, Subtype.val_injective.comp p.2.symm.injective⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun ⟨S₁, f₁⟩ h₁ ⟨S₂, f₂⟩ h₂ h ↦ ?_)
    (fun g _ ↦ ?_)
    (fun ⟨S, f⟩ _ ↦ ?_)
  · have hg : ∀ r : Fin k, (f₁.symm r).1 = (f₂.symm r).1 :=
      fun r ↦ congrFun (congrArg DFunLike.coe h) r
    have hS : S₁ = S₂ := by
      ext i; constructor <;> intro hi
      · have h1 := hg (f₁ ⟨i, hi⟩)
        simp only [Equiv.symm_apply_apply] at h1
        rw [h1]; exact (f₂.symm (f₁ ⟨i, hi⟩)).2
      · have h2 := hg (f₂ ⟨i, hi⟩)
        simp only [Equiv.symm_apply_apply] at h2
        rw [← h2]; exact (f₁.symm (f₂ ⟨i, hi⟩)).2
    subst hS
    refine Sigma.ext rfl (heq_of_eq (Equiv.symm_bijective.injective (Equiv.ext fun r ↦ ?_)))
    exact Subtype.ext (hg r)
  · let S : Finset (Fin N) := Finset.univ.image g
    have hS : S.card = k := by
      rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
    let bij : Fin k → S := fun r ↦ ⟨g r, Finset.mem_image_of_mem g (Finset.mem_univ r)⟩
    have hbij : Function.Bijective bij :=
      (Fintype.bijective_iff_injective_and_card bij).mpr
        ⟨fun a b hab ↦ g.injective (congrArg Subtype.val hab), by simp [Fintype.card_coe, hS]⟩
    refine ⟨⟨S, (Equiv.ofBijective bij hbij).symm⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, Finset.mem_univ _⟩, ?_⟩
    ext r; rfl
  · rw [← (Fintype.prod_equiv f (fun i : S ↦ (φ (f i) (y i.1) : ℂ))
      (fun r ↦ (φ r (y (f.symm r).1) : ℂ)) fun i ↦ by simp only [Equiv.symm_apply_apply]).symm]
    simp [y, Complex.ofReal_prod]

private lemma measurable_goeEig {N : ℕ} (i : Fin N) :
    Measurable fun g : Fin N × Fin N → ℝ ↦
      (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ (i.cast (Fintype.card_fin N).symm) := by
  have hsub_meas : Measurable (fun g : Fin N × Fin N → ℝ ↦
      (⟨gaussianEnsemble 1 N g, isHermitian_gaussianEnsemble 1 N g⟩ :
        {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
    (Matrix.measurable_iff.mpr fun a b ↦ measurable_gaussianEnsemble_one_apply N a b).subtype_mk
  have hc : Continuous (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
      A.2.eigenvalues₀ (i.cast (Fintype.card_fin N).symm)) :=
    (continuous_apply (i.cast (Fintype.card_fin N).symm)).comp
      (Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℂ))
  exact hc.measurable.comp hsub_meas

/-- Expectation version of `inv_factorial_mul_iteratedDeriv_goePolAvg` for `GOE(N)`. -/
theorem inv_factorial_mul_iteratedDeriv_goeGenAvgZ {N : ℕ} (k : ℕ) (u : ℝ)
    {φ : Fin k → ℝ → ℝ} (hφ_cont : ∀ r, Continuous (φ r))
    {M : Fin k → ℝ} (hφ_bd : ∀ r x, |φ r x| ≤ M r) :
    ((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k (goeGenAvgZ N k u φ) 0 =
      ((∫ g, empiricalCorrelationSum (gaussianEnsemble 1 N g)
        (isHermitian_gaussianEnsemble 1 N g) k u (stdSemicircleDensity u)
        (fun x ↦ ∏ r : Fin k, φ r (x r)) ∂(gaussianMatrixMeasure N) : ℝ) : ℂ) := by
  let y : (Fin N × Fin N → ℝ) → Fin N → ℝ := fun g i ↦
    (N : ℝ) * stdSemicircleDensity u *
      ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ (i.cast (Fintype.card_fin N).symm) - u)
  let coef : Finset (Fin N) → ℂ := fun S ↦
    ∫ g, (2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool, (rademacherSign s : ℂ) *
      ∏ i ∈ S, (rademacherComb φ s (y g i) : ℂ) ∂(gaussianMatrixMeasure N)
  have hy_meas : ∀ i : Fin N, Measurable (fun g ↦ y g i) := fun i ↦
    measurable_const.mul ((measurable_goeEig i).sub measurable_const)
  let Bψ : ℝ := ∑ r : Fin k, M r
  have hBψ : 0 ≤ Bψ := Finset.sum_nonneg fun r _ ↦ (abs_nonneg _).trans (hφ_bd r 0)
  have hint_prod : ∀ (s : Fin k → Bool) (S : Finset (Fin N)),
      Integrable (fun g ↦ ∏ i ∈ S, (rademacherComb φ s (y g i) : ℂ))
        (gaussianMatrixMeasure N) := fun s S ↦ by
    refine Integrable.of_bound
      (Finset.aestronglyMeasurable_fun_prod S fun i _ ↦
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_rademacherComb hφ_cont s).measurable.comp (hy_meas i))).aestronglyMeasurable)
      (Bψ ^ S.card) (ae_of_all _ fun g ↦ ?_)
    rw [norm_prod]
    calc ∏ i ∈ S, ‖(rademacherComb φ s (y g i) : ℂ)‖
        ≤ ∏ _i ∈ S, Bψ := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_rademacherComb_le hφ_bd s _
      _ = Bψ ^ S.card := by simp
  have hint_c : ∀ S : Finset (Fin N),
      Integrable (fun g ↦ (2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool, (rademacherSign s : ℂ) *
        ∏ i ∈ S, (rademacherComb φ s (y g i) : ℂ)) (gaussianMatrixMeasure N) := fun S ↦
    (integrable_finsetSum _ fun s _ ↦ (hint_prod s S).const_mul _).const_mul _
  have hgen_eq : ∀ z : ℂ, goeGenAvgZ N k u φ z =
      ∑ S : Finset (Fin N), coef S * z ^ S.card := fun z ↦ by
    have hz_s : ∀ s : Fin k → Bool, goeGenZ N k u φ s z =
        ∑ S : Finset (Fin N), (∫ g, ∏ i ∈ S, (rademacherComb φ s (y g i) : ℂ)
          ∂(gaussianMatrixMeasure N)) * z ^ S.card := fun s ↦ by
      rw [goeGenZ]
      have hexp : ∀ g, goePointGenPoly (gaussianEnsemble 1 N g)
          (isHermitian_gaussianEnsemble 1 N g) k u (stdSemicircleDensity u) φ s z =
          ∑ S : Finset (Fin N), (∏ i ∈ S, (rademacherComb φ s (y g i) : ℂ)) * z ^ S.card := by
        intro g
        rw [goePointGenPoly]
        simp_rw [add_comm (1 : ℂ), Finset.prod_add _ _ (Finset.univ : Finset (Fin N)),
          Finset.powerset_univ]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, y]
        ring
      simp_rw [hexp]
      rw [integral_finsetSum _ fun S _ ↦ (hint_prod s S).mul_const _]
      exact Finset.sum_congr rfl fun S _ ↦ integral_mul_const _ _
    rw [goeGenAvgZ]
    simp_rw [hz_s, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    dsimp only [coef]
    rw [integral_const_mul,
      integral_finsetSum _ fun s _ ↦ (hint_prod s S).const_mul _,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_const_mul]
    ring
  have heq_fun : goeGenAvgZ N k u φ = fun z ↦ ∑ S : Finset (Fin N), coef S * z ^ S.card :=
    funext hgen_eq
  rw [heq_fun]
  have hcd : ∀ S ∈ (Finset.univ : Finset (Finset (Fin N))),
      ContDiffAt ℂ k (fun z : ℂ ↦ coef S * z ^ S.card) 0 := fun S _ ↦
    contDiffAt_const.mul (contDiffAt_id.pow S.card)
  rw [iteratedDeriv_fun_sum hcd]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  have hfilt : (∑ S : Finset (Fin N),
      coef S * ((if k = S.card then S.card.factorial else 0 : ℕ) : ℂ)) =
      (k.factorial : ℂ) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k), coef S := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hSk : S.card = k
    · simp [hSk]; ring
    · simp [hSk, ne_comm.mp hSk]
  rw [hfilt, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), Complex.ofReal_one, one_mul]
  rw [← integral_finsetSum _ fun S _ ↦ hint_c S]
  have hpt_emp : ∀ g, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
      (2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool, (rademacherSign s : ℂ) *
        ∏ i ∈ S, (rademacherComb φ s (y g i) : ℂ) =
      (empiricalCorrelationSum (gaussianEnsemble 1 N g) (isHermitian_gaussianEnsemble 1 N g)
        k u (stdSemicircleDensity u) (fun x ↦ ∏ r : Fin k, φ r (x r)) : ℂ) := fun g ↦ by
    have hid := inv_factorial_mul_iteratedDeriv_goePolAvg
      (gaussianEnsemble 1 N g) (isHermitian_gaussianEnsemble 1 N g)
      k u (stdSemicircleDensity u) φ
    let c_g : Finset (Fin N) → ℂ := fun S ↦
      (2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool, (rademacherSign s : ℂ) *
        ∏ i ∈ S, (rademacherComb φ s (y g i) : ℂ)
    have hpoly : goePolAvg (gaussianEnsemble 1 N g) (isHermitian_gaussianEnsemble 1 N g)
        k u (stdSemicircleDensity u) φ = fun z ↦ ∑ S : Finset (Fin N), c_g S * z ^ S.card := by
      funext z; rw [goePolAvg]
      have hprod : ∀ s : Fin k → Bool,
          goePointGenPoly (gaussianEnsemble 1 N g) (isHermitian_gaussianEnsemble 1 N g)
            k u (stdSemicircleDensity u) φ s z =
          ∑ S : Finset (Fin N), (∏ i ∈ S, (rademacherComb φ s (y g i) : ℂ)) * z ^ S.card :=
        fun s ↦ by
          rw [goePointGenPoly]
          simp_rw [add_comm (1 : ℂ), Finset.prod_add _ _ (Finset.univ : Finset (Fin N)),
            Finset.powerset_univ]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, y]
          ring
      simp_rw [hprod, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [c_g, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hpoly] at hid
    have hcd_g : ∀ S ∈ (Finset.univ : Finset (Finset (Fin N))),
        ContDiffAt ℂ k (fun z : ℂ ↦ c_g S * z ^ S.card) 0 := fun S _ ↦
      contDiffAt_const.mul (contDiffAt_id.pow S.card)
    rw [iteratedDeriv_fun_sum hcd_g] at hid
    simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero] at hid
    have hfilt_g :
        (∑ S : Finset (Fin N),
          c_g S * ((if k = S.card then S.card.factorial else 0 : ℕ) : ℂ)) =
        (k.factorial : ℂ) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k), c_g S := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hSk : S.card = k
      · simp [hSk]; ring
      · simp [hSk, ne_comm.mp hSk]
    rw [hfilt_g, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), Complex.ofReal_one,
      one_mul] at hid
    exact hid
  simp_rw [hpt_emp]
  exact integral_ofReal

/-! ### Part 3: Analytic Fredholm extension, uniform disk, and square-root identification -/

/-- Complex `2 × 2` block Fredholm kernel truncated to `Ioc (-R) R × Ioc (-R) R`. -/
def goeBlockKerC (S D I : ℝ → ℝ → ℝ) (R : ℝ) (z : ℂ) {k : ℕ} (φ : Fin k → ℝ → ℝ)
    (s : Fin k → Bool) (p q : ℝ × Fin 2) : ℂ :=
  if p.1 ∈ Ioc (-R) R ∧ q.1 ∈ Ioc (-R) R then
    z * (-(rademacherComb φ s q.1 : ℂ)) * (blockKernel2 S D I p q : ℂ)
  else 0

/-- Definitional expansion of `ProbabilityTheory.goeBlockKerC`. -/
theorem goeBlockKerC_def (S D I : ℝ → ℝ → ℝ) (R : ℝ) (z : ℂ) {k : ℕ} (φ : Fin k → ℝ → ℝ)
    (s : Fin k → Bool) (p q : ℝ × Fin 2) :
    goeBlockKerC S D I R z φ s p q =
      if p.1 ∈ Ioc (-R) R ∧ q.1 ∈ Ioc (-R) R then
        z * (-(rademacherComb φ s q.1 : ℂ)) * (blockKernel2 S D I p q : ℂ)
      else 0 := rfl

@[simp] theorem goeBlockKerC_zero_z (S D I : ℝ → ℝ → ℝ) (R : ℝ) {k : ℕ} (φ : Fin k → ℝ → ℝ)
    (s : Fin k → Bool) (p q : ℝ × Fin 2) :
    goeBlockKerC S D I R 0 φ s p q = 0 := by
  simp [goeBlockKerC]

/-- Finite-`N` rescaled GOE complex Fredholm determinant for Rademacher pattern `s`. -/
def rademacherFredholmC (N k : ℕ) (u R : ℝ) (φ : Fin k → ℝ → ℝ)
    (s : Fin k → Bool) (z : ℂ) : ℂ :=
  measureFredholmDetC (twBlockMeasIoc (-R) R)
    (goeBlockKerC (rescaledGoeS N u) (rescaledGoeD N u) (rescaledGoeI N u) R z φ s)

/-- Definitional expansion of `ProbabilityTheory.rademacherFredholmC`. -/
theorem rademacherFredholmC_def (N k : ℕ) (u R : ℝ) (φ : Fin k → ℝ → ℝ)
    (s : Fin k → Bool) (z : ℂ) :
    rademacherFredholmC N k u R φ s z =
      measureFredholmDetC (twBlockMeasIoc (-R) R)
        (goeBlockKerC (rescaledGoeS N u) (rescaledGoeD N u) (rescaledGoeI N u) R z φ s) := rfl

/-- Limiting GOE sine-kernel complex Fredholm determinant for Rademacher pattern `s`. -/
def sineFredholmC (k : ℕ) (R : ℝ) (φ : Fin k → ℝ → ℝ) (s : Fin k → Bool) (z : ℂ) : ℂ :=
  measureFredholmDetC (twBlockMeasIoc (-R) R)
    (goeBlockKerC goeSineS goeSineD goeSineI R z φ s)

/-- Definitional expansion of `ProbabilityTheory.sineFredholmC`. -/
theorem sineFredholmC_def (k : ℕ) (R : ℝ) (φ : Fin k → ℝ → ℝ) (s : Fin k → Bool) (z : ℂ) :
    sineFredholmC k R φ s z =
      measureFredholmDetC (twBlockMeasIoc (-R) R)
        (goeBlockKerC goeSineS goeSineD goeSineI R z φ s) := rfl

lemma twBlockMeasIoc_univ_eq {a b : ℝ} (_hab : a ≤ b) :
    twBlockMeasIoc a b Set.univ = ENNReal.ofReal (2 * (b - a)) := by
  rw [twBlockMeasIoc_def, Measure.prod_apply MeasurableSet.univ]
  have h1 : ∀ y : ℝ, (Measure.count : Measure (Fin 2)) (Prod.mk y ⁻¹' Set.univ) = 2 := by
    intro y
    rw [Set.preimage_univ, Measure.count_apply MeasurableSet.univ]
    simp
  simp_rw [h1, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioc]
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2)]
  norm_num

lemma isFiniteMeasure_twBlockMeasIoc (a b : ℝ) : IsFiniteMeasure (twBlockMeasIoc a b) := by
  refine ⟨?_⟩
  by_cases hab : a < b
  · rw [twBlockMeasIoc_univ_eq hab.le]
    exact ENNReal.ofReal_lt_top
  · have hIoc : Ioc a b = ∅ := Set.Ioc_eq_empty hab
    rw [twBlockMeasIoc_def, hIoc, Measure.restrict_empty, Measure.prod_apply MeasurableSet.univ]
    simp

lemma twBlockMeasIoc_compl_Ioc_eq_zero (a b : ℝ) :
    twBlockMeasIoc a b {p : ℝ × Fin 2 | p.1 ∉ Ioc a b} = 0 := by
  rw [twBlockMeasIoc_def]
  have hm : MeasurableSet {p : ℝ × Fin 2 | p.1 ∉ Ioc a b} :=
    (measurableSet_Ioc.compl).preimage measurable_fst
  rw [Measure.prod_apply hm]
  have h0 : ∀ᵐ y ∂(volume.restrict (Ioc a b)),
      (Measure.count : Measure (Fin 2))
        (Prod.mk y ⁻¹' {p : ℝ × Fin 2 | p.1 ∉ Ioc a b}) = 0 := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
    have heq : Prod.mk y ⁻¹' {p : ℝ × Fin 2 | p.1 ∉ Ioc a b} = ∅ := by
      ext d; exact ⟨fun h ↦ h hy, False.elim⟩
    rw [heq, measure_empty]
  refine (lintegral_eq_zero_iff' ?_).mpr h0
  have h2 : (Measure.count : Measure (Fin 2)) Set.univ = 2 := by
    rw [Measure.count_apply MeasurableSet.univ]
    simp
  have heq : (fun y : ℝ ↦ (Measure.count : Measure (Fin 2))
        (Prod.mk y ⁻¹' {p : ℝ × Fin 2 | p.1 ∉ Ioc a b})) =
      fun y ↦ if y ∈ Ioc a b then (0 : ENNReal) else 2 := by
    ext y; by_cases hy : y ∈ Ioc a b
    · have hs : Prod.mk y ⁻¹' {p : ℝ × Fin 2 | p.1 ∉ Ioc a b} = ∅ := by
        ext d; exact ⟨fun h ↦ h hy, False.elim⟩
      rw [hs, measure_empty]
      simp only [hy, ↓reduceIte]
    · have hs : Prod.mk y ⁻¹' {p : ℝ × Fin 2 | p.1 ∉ Ioc a b} = Set.univ := by
        ext d; exact ⟨fun _ ↦ trivial, fun _ ↦ hy⟩
      rw [hs, h2]
      simp only [hy, ↓reduceIte]
  rw [heq]
  exact (Measurable.ite measurableSet_Ioc measurable_const measurable_const).aemeasurable

lemma measureFredholmDetC_goeBlockKerC_ofReal {S D I : ℝ → ℝ → ℝ} (R t : ℝ) {k : ℕ}
    (φ : Fin k → ℝ → ℝ) (s : Fin k → Bool) :
    measureFredholmDetC (twBlockMeasIoc (-R) R) (goeBlockKerC S D I R (t : ℂ) φ s) =
      (measureFredholmDet (twBlockMeasIoc (-R) R)
        (fun p q ↦ (-(t * rademacherComb φ s q.1)) * blockKernel2 S D I p q) : ℂ) := by
  let K_real : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦
    if p.1 ∈ Ioc (-R) R ∧ q.1 ∈ Ioc (-R) R then
      (-(t * rademacherComb φ s q.1)) * blockKernel2 S D I p q
    else 0
  have hC : goeBlockKerC S D I R (t : ℂ) φ s = fun p q ↦ (K_real p q : ℂ) := by
    ext p q
    simp only [goeBlockKerC, K_real]
    split_ifs <;> [simp [mul_assoc, neg_mul, mul_neg]; simp]
  rw [hC, measureFredholmDetC_ofReal]
  congr 1
  rw [measureFredholmDet_def, measureFredholmDet_def]
  congr 1; funext m
  congr 1
  rw [measureFredholmTerm_def, measureFredholmTerm_def]
  refine integral_congr_ae ?_
  have hpi : ∀ᵐ x : Fin m → ℝ × Fin 2 ∂Measure.pi (fun _ ↦ twBlockMeasIoc (-R) R),
      ∀ i : Fin m, (x i).1 ∈ Ioc (-R) R := by
    have _ := isFiniteMeasure_twBlockMeasIoc (-R) R
    rw [ae_all_iff]; intro i
    rw [ae_iff]
    let A : Set (ℝ × Fin 2) := {p : ℝ × Fin 2 | p.1 ∉ Ioc (-R) R}
    have hpre : {x : Fin m → ℝ × Fin 2 | ¬ (x i).1 ∈ Ioc (-R) R} =
        Set.pi Set.univ (fun j : Fin m ↦ if j = i then A else Set.univ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, A]
      constructor
      · intro hx j; split_ifs with hji <;> [simpa [hji] using hx; trivial]
      · intro hx; simpa using hx i
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [↓reduceIte]
    exact twBlockMeasIoc_compl_Ioc_eq_zero (-R) R
  filter_upwards [hpi] with x hx
  congr 1; ext i j
  dsimp only [Matrix.of_apply, K_real]
  simp only [hx i, hx j, and_self, ↓reduceIte]

private lemma measurable_blockKernel2 {S D I : ℝ → ℝ → ℝ}
    (hS : Measurable (Function.uncurry S)) (hD : Measurable (Function.uncurry D))
    (hI : Measurable (Function.uncurry I)) :
    Measurable (Function.uncurry (blockKernel2 S D I)) := by
  let g : (ℝ × Fin 2) × (ℝ × Fin 2) → ℝ := fun ⟨⟨s, a⟩, ⟨t, b⟩⟩ ↦
    if a = 0 then (if b = 0 then S s t else D s t) else (if b = 0 then I s t else S t s)
  have heq : Function.uncurry (blockKernel2 S D I) = g := by
    ext ⟨⟨s, a⟩, ⟨t, b⟩⟩
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [g, blockKernel2_zero_zero, blockKernel2_zero_one,
        blockKernel2_one_zero, blockKernel2_one_one]
  rw [heq]
  have hS1 : Measurable fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ S p.1.1 p.2.1 :=
    hS.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hS2 : Measurable fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ S p.2.1 p.1.1 :=
    hS.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))
  have hD1 : Measurable fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ D p.1.1 p.2.1 :=
    hD.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hI1 : Measurable fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ I p.1.1 p.2.1 :=
    hI.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hmSet0 : MeasurableSet {p : (ℝ × Fin 2) × (ℝ × Fin 2) | p.1.2 = (0 : Fin 2)} :=
    (measurableSet_singleton 0).preimage (measurable_snd.comp measurable_fst)
  have hmSet1 : MeasurableSet {p : (ℝ × Fin 2) × (ℝ × Fin 2) | p.2.2 = (0 : Fin 2)} :=
    (measurableSet_singleton 0).preimage (measurable_snd.comp measurable_snd)
  exact Measurable.ite hmSet0 (Measurable.ite hmSet1 hS1 hD1) (Measurable.ite hmSet1 hI1 hS2)

private lemma measurable_skewSign : Measurable skewSign := by
  have heq : skewSign =
      fun x : ℝ ↦ if 0 < x then (1 / 2 : ℝ) else if x < 0 then -1 / 2 else 0 := by
    ext x; rw [skewSign_def]; split_ifs <;> ring
  rw [heq]
  exact Measurable.ite (measurableSet_Ioi) measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma measurable_rescaledGoeBlock {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ} (hu : u ∈ Ioo (-2 : ℝ) 2) :
    Measurable (Function.uncurry (rescaledGoeS N u)) ∧
    Measurable (Function.uncurry (rescaledGoeD N u)) ∧
    Measurable (Function.uncurry (rescaledGoeI N u)) := by
  have hα : 0 < goeBulkAlpha N u := by
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hρ : 0 < stdSemicircleDensity u := stdSemicircleDensity_pos_iff.mpr hu
    rw [goeBulkAlpha_def]; positivity
  have hc : Continuous (fun p : ℝ × ℝ ↦ (goeBulkCoord N u p.1, goeBulkCoord N u p.2)) := by
    refine Continuous.prodMk ?_ ?_ <;>
      exact continuous_const.add ((by fun_prop : Continuous _).div_const _)
  have hmS : Continuous (Function.uncurry (rescaledGoeS N u)) := by
    have heq : Function.uncurry (rescaledGoeS N u) =
        fun p : ℝ × ℝ ↦ (goeBulkAlpha N u)⁻¹ *
          Function.uncurry (goeKernelS N) (goeBulkCoord N u p.1, goeBulkCoord N u p.2) := rfl
    rw [heq]; exact continuous_const.mul ((continuous_goeKernelS N).comp hc)
  have hmD : Continuous (Function.uncurry (rescaledGoeD N u)) := by
    have heq : Function.uncurry (rescaledGoeD N u) =
        fun p : ℝ × ℝ ↦ (goeBulkAlpha N u)⁻¹ ^ 2 *
          Function.uncurry (goeKernelD N) (goeBulkCoord N u p.1, goeBulkCoord N u p.2) := rfl
    rw [heq]; exact continuous_const.mul ((continuous_goeKernelD N).comp hc)
  have hmIS : Continuous (Function.uncurry (rescaledGoeISmooth N u)) := by
    have heq : Function.uncurry (rescaledGoeISmooth N u) =
        fun p : ℝ × ℝ ↦ Function.uncurry (goeKernelISmooth N)
          (goeBulkCoord N u p.1, goeBulkCoord N u p.2) := rfl
    rw [heq]; exact (continuous_goeKernelISmooth N).comp hc
  have hmI : Measurable (Function.uncurry (rescaledGoeI N u)) := by
    have heq : Function.uncurry (rescaledGoeI N u) =
        fun p : ℝ × ℝ ↦
          Function.uncurry (rescaledGoeISmooth N u) p - skewSign (p.1 - p.2) := by
      ext p; exact rescaledGoeI_eq_sub_skewSign hα p.1 p.2
    rw [heq]
    exact hmIS.measurable.sub (measurable_skewSign.comp (measurable_fst.sub measurable_snd))
  exact ⟨hmS.measurable, hmD.measurable, hmI⟩

private lemma measurable_goeSineBlock :
    Measurable (Function.uncurry goeSineS) ∧
    Measurable (Function.uncurry goeSineD) ∧
    Measurable (Function.uncurry goeSineI) := by
  refine ⟨continuous_sineKernel.measurable, continuous_goeSineD.measurable, ?_⟩
  have heq : Function.uncurry goeSineI =
      fun p : ℝ × ℝ ↦ Function.uncurry goeSineISmooth p - skewSign (p.1 - p.2) := by
    ext p; exact goeSineI_def p.1 p.2
  rw [heq]
  exact continuous_goeSineISmooth.measurable.sub
    (measurable_skewSign.comp (measurable_fst.sub measurable_snd))

private lemma measurable_goeBlockKerC {S D I : ℝ → ℝ → ℝ} {R : ℝ} (z : ℂ) {k : ℕ}
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ r, Continuous (φ r)) (s : Fin k → Bool)
    (hS : Measurable (Function.uncurry S)) (hD : Measurable (Function.uncurry D))
    (hI : Measurable (Function.uncurry I)) :
    Measurable (Function.uncurry (goeBlockKerC S D I R z φ s)) := by
  have hmSet : MeasurableSet
      {p : (ℝ × Fin 2) × (ℝ × Fin 2) | p.1.1 ∈ Ioc (-R) R ∧ p.2.1 ∈ Ioc (-R) R} :=
    (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)).inter
      (measurableSet_Ioc.preimage (measurable_fst.comp measurable_snd))
  have hmRad : Measurable fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
      (-(rademacherComb φ s p.2.1 : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_rademacherComb hφ s).measurable.comp
        (measurable_fst.comp measurable_snd))).neg
  have hmBlk : Measurable fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
      Complex.ofReal (Function.uncurry (blockKernel2 S D I) p) :=
    Complex.continuous_ofReal.measurable.comp (measurable_blockKernel2 hS hD hI)
  have heq : Function.uncurry (goeBlockKerC S D I R z φ s) =
      fun p ↦ if p.1.1 ∈ Ioc (-R) R ∧ p.2.1 ∈ Ioc (-R) R then
        z * (-(rademacherComb φ s p.2.1 : ℂ)) *
          Complex.ofReal (Function.uncurry (blockKernel2 S D I) p)
      else 0 := rfl
  rw [heq]
  exact Measurable.ite hmSet ((measurable_const.mul hmRad).mul hmBlk) measurable_const

lemma differentiableOn_rademacherFredholmC {N k : ℕ} (hN : 1 ≤ N)
    {a₀ b₀ u R : ℝ} (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hu : u ∈ Icc a₀ b₀) (hR : 0 < R)
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ r, Continuous (φ r))
    {M : Fin k → ℝ} (hφ_bd : ∀ r x, |φ r x| ≤ M r) (s : Fin k → Bool) :
    DifferentiableOn ℂ (rademacherFredholmC N k u R φ s) (Metric.ball 0 2) := by
  have _ := isFiniteMeasure_twBlockMeasIoc (-R) R
  have hu_Ioo : u ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ha₀, hu.1], by linarith [hb₀, hu.2]⟩
  obtain ⟨hS_m, hD_m, hI_m⟩ := measurable_rescaledGoeBlock hN hu_Ioo
  obtain ⟨C₀, hC₀_pos, hC₀_bd⟩ := exists_uniform_bulk_bound_rescaledGoe ha₀ hb₀ hR
  set Bψ : ℝ := ∑ r : Fin k, M r
  have hBψ : 0 ≤ Bψ := Finset.sum_nonneg fun r _ ↦ (abs_nonneg _).trans (hφ_bd r 0)
  set w : (ℝ × Fin 2) → ℝ := fun _ ↦ Real.sqrt (2 * Bψ * C₀)
  have hw0 : ∀ x, 0 ≤ w x := fun _ ↦ Real.sqrt_nonneg _
  have hw_sq : ∀ x y, w x * w y = 2 * Bψ * C₀ := fun _ _ ↦
    Real.mul_self_sqrt (by positivity)
  have hblk_bd : ∀ p q : ℝ × Fin 2, p.1 ∈ Ioc (-R) R → q.1 ∈ Ioc (-R) R →
      |blockKernel2 (rescaledGoeS N u) (rescaledGoeD N u) (rescaledGoeI N u) p q| ≤ C₀ := by
    intro ⟨s₁, d₁⟩ ⟨t₁, d₂⟩ hs ht
    have hs' : s₁ ∈ Icc (-R) R := Ioc_subset_Icc_self hs
    have ht' : t₁ ∈ Icc (-R) R := Ioc_subset_Icc_self ht
    obtain ⟨h1, h2, _, h4⟩ := hC₀_bd N hN u hu s₁ hs' t₁ ht'
    obtain ⟨h1', _, _, _⟩ := hC₀_bd N hN u hu t₁ ht' s₁ hs'
    have hd1 : d₁ = 0 ∨ d₁ = 1 := by fin_cases d₁ <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hd2 : d₂ = 0 ∨ d₂ = 1 := by fin_cases d₂ <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl <;>
      simp [blockKernel2_zero_zero, blockKernel2_zero_one,
        blockKernel2_one_zero, blockKernel2_one_one, h1, h2, h4, h1']
  have hK_bd : ∀ (z : ℂ), ‖z‖ ≤ 2 → ∀ p q : ℝ × Fin 2,
      ‖goeBlockKerC (rescaledGoeS N u) (rescaledGoeD N u) (rescaledGoeI N u) R z φ s p q‖ ≤
        w p * w q := by
    intro z hz p q
    rw [hw_sq p q]
    simp only [goeBlockKerC]
    split_ifs with hpq
    · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs]
      have h1 : |rademacherComb φ s q.1| ≤ Bψ := abs_rademacherComb_le hφ_bd s q.1
      have h2 : |blockKernel2 (rescaledGoeS N u) (rescaledGoeD N u)
          (rescaledGoeI N u) p q| ≤ C₀ := hblk_bd p q hpq.1 hpq.2
      exact (by gcongr : ‖z‖ * |rademacherComb φ s q.1| *
        |blockKernel2 (rescaledGoeS N u) (rescaledGoeD N u) (rescaledGoeI N u) p q| ≤
        2 * Bψ * C₀)
    · simp only [norm_zero]; positivity
  refine differentiableOn_measureFredholmDetC Metric.isOpen_ball
    (fun z _ ↦ measurable_goeBlockKerC z hφ s hS_m hD_m hI_m) hw0 hw0
    (fun z hz p q ↦ hK_bd z (by simpa using (Metric.mem_ball.mp hz).le) p q)
    (fun _ _ p q ↦ hK_bd 1 (by norm_num) p q)
    (fun z _ p q ↦ ?_) ((integrable_const _).congr (ae_of_all _ fun x ↦ (hw_sq x x).symm))
  simp only [goeBlockKerC]
  split_ifs with hpq
  · simpa [neg_mul] using ((hasDerivAt_id z).neg.mul_const _).mul_const _
  · exact hasDerivAt_const z 0

lemma differentiableOn_sineFredholmC {k : ℕ} {R : ℝ} (hR : 0 < R)
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ r, Continuous (φ r))
    {M : Fin k → ℝ} (hφ_bd : ∀ r x, |φ r x| ≤ M r) (s : Fin k → Bool) :
    DifferentiableOn ℂ (sineFredholmC k R φ s) (Metric.ball 0 2) := by
  have _ := isFiniteMeasure_twBlockMeasIoc (-R) R
  obtain ⟨hS_m, hD_m, hI_m⟩ := measurable_goeSineBlock
  have hsin_bd : ∀ p q : ℝ × Fin 2, p.1 ∈ Ioc (-R) R → q.1 ∈ Ioc (-R) R →
      |blockKernel2 goeSineS goeSineD goeSineI p q| ≤
        max (1 + Real.pi ^ 2 * (2 * R)) (2 * R + 1) := by
    intro ⟨s₁, d₁⟩ ⟨t₁, d₂⟩ hs ht
    have hst : |s₁ - t₁| ≤ 2 * R :=
      abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    have hS : |goeSineS s₁ t₁| ≤ 1 := by
      rw [goeSineS_def]; exact abs_sineKernel_le_one s₁ t₁
    have hS' : |goeSineS t₁ s₁| ≤ 1 := by
      rw [goeSineS_def]; exact abs_sineKernel_le_one t₁ s₁
    have hD : |goeSineD s₁ t₁| ≤ Real.pi ^ 2 * (2 * R) :=
      (abs_goeSineD_le s₁ t₁).trans (mul_le_mul_of_nonneg_left hst (by positivity))
    have hIS : |goeSineISmooth s₁ t₁| ≤ |s₁ - t₁| := by
      rw [goeSineISmooth_eq_zero_sub]
      have h1 : ∀ v ∈ uIcc (0 : ℝ) (s₁ - t₁), ‖sineKernel v 0‖ ≤ (1 : ℝ) :=
        fun v _ ↦ by rw [Real.norm_eq_abs]; exact abs_sineKernel_le_one v 0
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv ↦
        h1 v (Set.uIoc_subset_uIcc hv))
      simpa [Real.norm_eq_abs] using h2
    have hI : |goeSineI s₁ t₁| ≤ 2 * R + 1 := by
      rw [goeSineI_def]
      have hsk : |skewSign (s₁ - t₁)| ≤ 1 := by rw [skewSign_def]; split_ifs <;> norm_num
      exact (abs_sub _ _).trans (by linarith)
    have hd1 : d₁ = 0 ∨ d₁ = 1 := by fin_cases d₁ <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hd2 : d₂ = 0 ∨ d₂ = 1 := by fin_cases d₂ <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl <;>
      simp only [blockKernel2_zero_zero, blockKernel2_zero_one,
        blockKernel2_one_zero, blockKernel2_one_one]
    · exact hS.trans (le_trans (by linarith [show 0 ≤ Real.pi ^ 2 * (2 * R) by positivity])
        (le_max_left _ _))
    · exact hD.trans (le_trans (by linarith) (le_max_left _ _))
    · exact hI.trans (le_max_right _ _)
    · exact hS'.trans (le_trans (by linarith [show 0 ≤ Real.pi ^ 2 * (2 * R) by positivity])
        (le_max_left _ _))
  set C₁ : ℝ := max (1 + Real.pi ^ 2 * (2 * R)) (2 * R + 1)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set Bψ : ℝ := ∑ r : Fin k, M r
  have hBψ : 0 ≤ Bψ := Finset.sum_nonneg fun r _ ↦ (abs_nonneg _).trans (hφ_bd r 0)
  set w : (ℝ × Fin 2) → ℝ := fun _ ↦ Real.sqrt (2 * Bψ * C₁)
  have hw0 : ∀ x, 0 ≤ w x := fun _ ↦ Real.sqrt_nonneg _
  have hw_sq : ∀ x y, w x * w y = 2 * Bψ * C₁ := fun _ _ ↦ Real.mul_self_sqrt (by positivity)
  have hK_bd : ∀ (z : ℂ), ‖z‖ ≤ 2 → ∀ p q : ℝ × Fin 2,
      ‖goeBlockKerC goeSineS goeSineD goeSineI R z φ s p q‖ ≤ w p * w q := by
    intro z hz p q
    rw [hw_sq p q]
    simp only [goeBlockKerC]
    split_ifs with hpq
    · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs]
      have h1 : |rademacherComb φ s q.1| ≤ Bψ := abs_rademacherComb_le hφ_bd s q.1
      have h2 : |blockKernel2 goeSineS goeSineD goeSineI p q| ≤ C₁ :=
        hsin_bd p q hpq.1 hpq.2
      exact (by gcongr : ‖z‖ * |rademacherComb φ s q.1| *
        |blockKernel2 goeSineS goeSineD goeSineI p q| ≤ 2 * Bψ * C₁)
    · simp only [norm_zero]; positivity
  refine differentiableOn_measureFredholmDetC Metric.isOpen_ball
    (fun z _ ↦ measurable_goeBlockKerC z hφ s hS_m hD_m hI_m) hw0 hw0
    (fun z hz p q ↦ hK_bd z (by simpa using (Metric.mem_ball.mp hz).le) p q)
    (fun _ _ p q ↦ hK_bd 1 (by norm_num) p q)
    (fun z _ p q ↦ ?_) ((integrable_const _).congr (ae_of_all _ fun x ↦ (hw_sq x x).symm))
  simp only [goeBlockKerC]
  split_ifs with hpq
  · simpa [neg_mul] using ((hasDerivAt_id z).neg.mul_const _).mul_const _
  · exact hasDerivAt_const z 0

lemma differentiable_goeGenZ (N k : ℕ) (u : ℝ) {φ : Fin k → ℝ → ℝ} (hφ : ∀ r, Continuous (φ r))
    {M : Fin k → ℝ} (hφ_bd : ∀ r x, |φ r x| ≤ M r) (s : Fin k → Bool) :
    Differentiable ℂ (goeGenZ N k u φ s) := by
  let y : (Fin N × Fin N → ℝ) → Fin N → ℝ := fun g i ↦
    (N : ℝ) * stdSemicircleDensity u *
      ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ (i.cast (Fintype.card_fin N).symm) - u)
  let coef : Finset (Fin N) → ℂ := fun S ↦
    ∫ g, ∏ i ∈ S, (rademacherComb φ s (y g i) : ℂ) ∂(gaussianMatrixMeasure N)
  have hy_meas : ∀ i : Fin N, Measurable (fun g ↦ y g i) := fun i ↦
    measurable_const.mul ((measurable_goeEig i).sub measurable_const)
  let Bψ : ℝ := ∑ r : Fin k, M r
  have hBψ : 0 ≤ Bψ := Finset.sum_nonneg fun r _ ↦ (abs_nonneg _).trans (hφ_bd r 0)
  have hint_prod : ∀ S : Finset (Fin N),
      Integrable (fun g ↦ ∏ i ∈ S, (rademacherComb φ s (y g i) : ℂ))
        (gaussianMatrixMeasure N) := fun S ↦ by
    refine Integrable.of_bound
      (Finset.aestronglyMeasurable_fun_prod S fun i _ ↦
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_rademacherComb hφ s).measurable.comp (hy_meas i))).aestronglyMeasurable)
      (Bψ ^ S.card) (ae_of_all _ fun g ↦ ?_)
    rw [norm_prod]
    calc ∏ i ∈ S, ‖(rademacherComb φ s (y g i) : ℂ)‖
        ≤ ∏ _i ∈ S, Bψ := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_rademacherComb_le hφ_bd s _
      _ = Bψ ^ S.card := by simp
  have heq : goeGenZ N k u φ s = fun z ↦ ∑ S : Finset (Fin N), coef S * z ^ S.card := by
    funext z
    rw [goeGenZ]
    have hexp : ∀ g, goePointGenPoly (gaussianEnsemble 1 N g)
        (isHermitian_gaussianEnsemble 1 N g) k u (stdSemicircleDensity u) φ s z =
        ∑ S : Finset (Fin N), (∏ i ∈ S, (rademacherComb φ s (y g i) : ℂ)) * z ^ S.card := by
      intro g
      rw [goePointGenPoly]
      simp_rw [add_comm (1 : ℂ), Finset.prod_add _ _ (Finset.univ : Finset (Fin N)),
        Finset.powerset_univ]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, y]
      ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun S _ ↦ (hint_prod S).mul_const _]
    exact Finset.sum_congr rfl fun S _ ↦ integral_mul_const _ _
  rw [heq]
  exact Differentiable.fun_sum fun S _ ↦ (differentiable_id.pow S.card).const_mul _

theorem goeGenZ_sq_eq_rademacherFredholmC {N k : ℕ} (hN : 1 ≤ N)
    {a₀ b₀ u R : ℝ} (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hu : u ∈ Icc a₀ b₀) (hR : 0 < R)
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ r, Continuous (φ r))
    {M : Fin k → ℝ} (hφ_bd : ∀ r x, |φ r x| ≤ M r)
    (hφ_supp : ∀ r x, x ∉ Ioo (-R) R → φ r x = 0)
    (s : Fin k → Bool) {z : ℂ} (hz : z ∈ Metric.ball 0 2) :
    goeGenZ N k u φ s z ^ 2 = rademacherFredholmC N k u R φ s z := by
  have hu_Ioo : u ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ha₀, hu.1], by linarith [hb₀, hu.2]⟩
  have hLHS_an : AnalyticOnNhd ℂ (fun w ↦ goeGenZ N k u φ s w ^ 2) (Metric.ball 0 2) :=
    ((differentiable_goeGenZ N k u hφ hφ_bd s).pow 2).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have hRHS_an : AnalyticOnNhd ℂ (rademacherFredholmC N k u R φ s) (Metric.ball 0 2) :=
    (differentiableOn_rademacherFredholmC hN ha₀ hb₀ hu hR hφ hφ_bd s).analyticOnNhd
      Metric.isOpen_ball
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ),
      goeGenZ N k u φ s w ^ 2 = rademacherFredholmC N k u R φ s w := by
    by_contra h_not
    rw [Filter.not_frequently, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_not
    obtain ⟨δ, hδ, h_all⟩ := h_not
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hδ zero_lt_one)
    let t : ℝ := 1 / ((m : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have ht_lt : t < δ := hm.trans_le (min_le_left _ _)
    have htz_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have htz_dist : dist (t : ℂ) 0 < δ := by
      simpa [Complex.dist_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos] using ht_lt
    have hne := h_all htz_dist htz_ne
    apply hne
    let ψ : ℝ → ℝ := fun x ↦ t * rademacherComb φ s x
    have hψ_cont : Continuous ψ := continuous_const.mul (continuous_rademacherComb hφ s)
    have hψ_bd : ∀ x, |ψ x| ≤ t * ∑ r : Fin k, M r := fun x ↦ by
      rw [abs_mul, abs_of_pos ht_pos]
      exact mul_le_mul_of_nonneg_left (abs_rademacherComb_le hφ_bd s x) ht_pos.le
    have hψ_supp : ∀ x, x ∉ Ioo (-R) R → ψ x = 0 := fun x hx ↦ by
      simp [ψ, rademacherComb_eq_zero_of_notMem hφ_supp s hx]
    have hgen_real : goeGenZ N k u φ s (t : ℂ) =
        ((∫ g, ∏ i : Fin N, (1 + ψ ((N : ℝ) * stdSemicircleDensity u *
          ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (finCongr (Fintype.card_fin N).symm i) - u)))
          ∂(gaussianMatrixMeasure N) : ℝ) : ℂ) := by
      have hpt : ∀ g, goePointGenPoly (gaussianEnsemble 1 N g)
          (isHermitian_gaussianEnsemble 1 N g) k u (stdSemicircleDensity u) φ s (t : ℂ) =
          ((∏ i : Fin N, (1 + ψ ((N : ℝ) * stdSemicircleDensity u *
            ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
              (finCongr (Fintype.card_fin N).symm i) - u))) : ℝ) : ℂ) := by
        intro g
        rw [goePointGenPoly, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [ψ, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
        rfl
      rw [goeGenZ]
      simp_rw [hpt]
      exact integral_ofReal
    rw [hgen_real, ← Complex.ofReal_pow,
      integral_goe_one_add_sq_eq_rescaledFredholmDet hN hu_Ioo hR hψ_cont hψ_bd hψ_supp,
      rademacherFredholmC, measureFredholmDetC_goeBlockKerC_ofReal]
  exact hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an
    (convex_ball (0 : ℂ) 2).isPreconnected (Metric.mem_ball_self (by norm_num)) hfreq hz

private lemma nat_pow_le_factorial_sq (m : ℕ) : m ^ m ≤ (m.factorial) ^ 2 := by
  have hprod : (Finset.prod (Finset.range m) fun i ↦ (i + 1) * (m - i)) = (m.factorial) ^ 2 := by
    rw [Finset.prod_mul_distrib]
    have h1 : (Finset.prod (Finset.range m) fun i ↦ i + 1) = m.factorial := by
      induction m with
      | zero => simp
      | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]
    have h2 : (Finset.prod (Finset.range m) fun i ↦ m - i) = m.factorial := by
      have hrefl := Finset.prod_range_reflect (fun i ↦ i + 1) m
      rw [← h1]
      refine Eq.trans ?_ hrefl
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      omega
    rw [h1, h2, sq]
  rw [← hprod]
  have hge : Finset.prod (Finset.range m) (fun _ ↦ m) ≤
      Finset.prod (Finset.range m) (fun i ↦ (i + 1) * (m - i)) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    have h1 : i * 1 ≤ i * (m - i) := Nat.mul_le_mul_left i (by omega)
    calc m = i + (m - i) := (Nat.add_sub_cancel' him.le).symm
      _ ≤ i * (m - i) + (m - i) := Nat.add_le_add_right (by simpa using h1) _
      _ = (i + 1) * (m - i) := by ring
  simpa [Finset.prod_const, Finset.card_range] using hge

lemma rpow_half_le_factorial (m : ℕ) : (m : ℝ) ^ ((m : ℝ) / 2) ≤ (m.factorial : ℝ) := by
  have hnat : ((m ^ m : ℕ) : ℝ) ≤ (((m.factorial) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (nat_pow_le_factorial_sq m)
  push_cast at hnat
  have hsq : Real.sqrt ((m : ℝ) ^ m) ≤ Real.sqrt ((m.factorial : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt hnat
  rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (m : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg m), mul_one_div] at hsq
  exact hsq

lemma norm_measureFredholmDetC_sub_one_le {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε)
    {K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℂ} (hKm : Measurable (Function.uncurry K))
    (hK : ∀ p q : ℝ × Fin 2, ‖K p q‖ ≤ ε)
    (hsmall : ε * (4 * R) ≤ 1 / 2) :
    ‖measureFredholmDetC (twBlockMeasIoc (-R) R) K - 1‖ ≤ 2 * (ε * (4 * R)) := by
  have _ := isFiniteMeasure_twBlockMeasIoc (-R) R
  let w : (ℝ × Fin 2) → ℝ := fun _ ↦ Real.sqrt ε
  have hw0 : ∀ x, 0 ≤ w x := fun _ ↦ Real.sqrt_nonneg _
  have hw_sq : ∀ x y, w x * w y = ε := fun _ _ ↦ Real.mul_self_sqrt hε
  have hI : ∫ x, w x * w x ∂(twBlockMeasIoc (-R) R) = ε * (4 * R) := by
    simp_rw [hw_sq, integral_const, smul_eq_mul, Measure.real,
      twBlockMeasIoc_univ_eq (by linarith : -R ≤ R)]
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  let q : ℝ := ε * (4 * R)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt1 : q < 1 := by linarith
  have hterm_bd : ∀ m : ℕ,
      ‖(-1 : ℂ) ^ m / (m.factorial : ℂ) *
          measureFredholmTermC (twBlockMeasIoc (-R) R) K m‖ ≤ q ^ m := fun m ↦ by
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    have hint_w : Integrable (fun x ↦ w x * w x) (twBlockMeasIoc (-R) R) :=
      (integrable_const ε).congr (ae_of_all _ fun x ↦ (hw_sq x x).symm)
    have hm := norm_measureFredholmTermC_le hKm hw0 hw0
      (fun p q ↦ (hK p q).trans_eq (hw_sq p q).symm) hint_w m
    rw [hI] at hm
    calc (1 : ℝ) / (m.factorial : ℝ) * ‖measureFredholmTermC (twBlockMeasIoc (-R) R) K m‖
        ≤ (1 / (m.factorial : ℝ)) * ((m : ℝ) ^ ((m : ℝ) / 2) * q ^ m) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = ((m : ℝ) ^ ((m : ℝ) / 2) / (m.factorial : ℝ)) * q ^ m := by ring
      _ ≤ 1 * q ^ m := by
          gcongr
          rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos m))]
          exact rpow_half_le_factorial m
      _ = q ^ m := one_mul _
  have hsum_q : Summable (fun m : ℕ ↦ q ^ m) := summable_geometric_of_lt_one hq_nn hq_lt1
  have hsum_ser : Summable (fun m : ℕ ↦
      (-1 : ℂ) ^ m / (m.factorial : ℂ) * measureFredholmTermC (twBlockMeasIoc (-R) R) K m) :=
    Summable.of_norm_bounded hsum_q hterm_bd
  rw [measureFredholmDetC_def, hsum_ser.tsum_eq_zero_add]
  have h0 : (-1 : ℂ) ^ 0 / ((0 : ℕ).factorial : ℂ) *
      measureFredholmTermC (twBlockMeasIoc (-R) R) K 0 = 1 := by simp
  rw [h0, add_sub_cancel_left]
  calc ‖∑' m : ℕ, (-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ) *
          measureFredholmTermC (twBlockMeasIoc (-R) R) K (m + 1)‖
      ≤ ∑' m : ℕ, ‖(-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ) *
          measureFredholmTermC (twBlockMeasIoc (-R) R) K (m + 1)‖ :=
        norm_tsum_le_tsum_norm (hsum_ser.norm.comp_injective Nat.succ_injective)
    _ ≤ ∑' m : ℕ, q ^ (m + 1) := by
        refine Summable.tsum_le_tsum (fun m ↦ hterm_bd (m + 1))
          (hsum_ser.norm.comp_injective Nat.succ_injective)
          (hsum_q.comp_injective Nat.succ_injective)
    _ = q * ∑' m : ℕ, q ^ m := by
        simp_rw [pow_succ', tsum_mul_left]
    _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq_nn hq_lt1]
    _ ≤ 2 * q := by
        have h1q : (1 / 2 : ℝ) ≤ 1 - q := by linarith
        have hinv : (1 - q)⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        rw [mul_comm 2 q]
        exact mul_le_mul_of_nonneg_left hinv hq_nn

lemma goeGenZ_eq_exp_half_log_of_norm_sub_one_lt {N k : ℕ} (hN : 1 ≤ N)
    {a₀ b₀ u R : ℝ} (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hu : u ∈ Icc a₀ b₀) (hR : 0 < R)
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ r, Continuous (φ r))
    {M : Fin k → ℝ} (hφ_bd : ∀ r x, |φ r x| ≤ M r)
    (hφ_supp : ∀ r x, x ∉ Ioo (-R) R → φ r x = 0)
    (s : Fin k → Bool) {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 2)
    (hbd : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      ‖rademacherFredholmC N k u R φ s z - 1‖ < 1 / 2) :
    ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      goeGenZ N k u φ s z =
        Complex.exp ((1 / 2 : ℂ) * Complex.log (rademacherFredholmC N k u R φ s z)) := by
  let F : ℂ → ℂ := rademacherFredholmC N k u R φ s
  let G : ℂ → ℂ := goeGenZ N k u φ s
  let H : ℂ → ℂ := fun z ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (F z))
  have hF_slit : ∀ z ∈ Metric.ball (0 : ℂ) r₀, F z ∈ Complex.slitPlane := fun z hz ↦ by
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : |(F z).re - 1| ≤ ‖F z - 1‖ := by
      simpa using Complex.abs_re_le_norm (F z - 1)
    have hlt := (abs_lt.mp (hre.trans_lt (hbd z hz))).1
    linarith
  have hF_ne : ∀ z ∈ Metric.ball (0 : ℂ) r₀, F z ≠ 0 := fun z hz h0 ↦ by
    have hs := hF_slit z hz; simp [h0, Complex.mem_slitPlane_iff] at hs
  have hH_sq : ∀ z ∈ Metric.ball (0 : ℂ) r₀, H z ^ 2 = F z := fun z hz ↦ by
    dsimp only [H]
    rw [← Complex.exp_nat_mul, ← mul_assoc]
    norm_num
    exact Complex.exp_log (hF_ne z hz)
  have hH_ne : ∀ z ∈ Metric.ball (0 : ℂ) r₀, H z ≠ 0 := fun _ _ ↦ Complex.exp_ne_zero _
  have hG_cont : ContinuousOn G (Metric.ball 0 r₀) :=
    (differentiable_goeGenZ N k u hφ hφ_bd s).continuous.continuousOn
  have hF_cont : ContinuousOn F (Metric.ball 0 r₀) :=
    ((differentiableOn_rademacherFredholmC hN ha₀ hb₀ hu hR hφ hφ_bd s).mono
      (Metric.ball_subset_ball hr₀_le)).continuousOn
  have hH_cont : ContinuousOn H (Metric.ball 0 r₀) := by
    refine ContinuousOn.cexp (continuousOn_const.mul ?_)
    intro z hz
    exact (continuousAt_clog (hF_slit z hz)).continuousWithinAt.comp (hF_cont z hz)
      (Set.mapsTo_univ _ _)
  let Q : ℂ → ℂ := fun z ↦ G z / H z
  have hQ_cont : ContinuousOn Q (Metric.ball 0 r₀) :=
    hG_cont.div hH_cont hH_ne
  have hQ_pm : ∀ z ∈ Metric.ball (0 : ℂ) r₀, Q z = 1 ∨ Q z = -1 := fun z hz ↦ by
    have hsq : Q z ^ 2 = 1 := by
      have hG2 : G z ^ 2 = F z :=
        goeGenZ_sq_eq_rademacherFredholmC hN ha₀ hb₀ hu hR hφ hφ_bd hφ_supp s
          (Metric.ball_subset_ball hr₀_le hz)
      dsimp only [Q]
      rw [div_pow, hG2, hH_sq z hz, div_self (hF_ne z hz)]
    have hmul : (Q z - 1) * (Q z + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hmul with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  have h0_mem : (0 : ℂ) ∈ Metric.ball 0 r₀ := Metric.mem_ball_self hr₀_pos
  have hQ0 : Q 0 = 1 := by
    have hG0 : G 0 = 1 := by
      simp [G, goeGenZ, goePointGenPoly]
    have hF0 : F 0 = 1 := by
      have hK0 :
          goeBlockKerC (rescaledGoeS N u) (rescaledGoeD N u) (rescaledGoeI N u) R 0 φ s =
          fun _ _ ↦ (0 : ℂ) := by
        ext p q; simp [goeBlockKerC]
      rw [show F 0 = rademacherFredholmC N k u R φ s 0 from rfl, rademacherFredholmC, hK0,
        measureFredholmDetC_def]
      have hterm : ∀ m : ℕ, measureFredholmTermC (twBlockMeasIoc (-R) R)
          (fun _ _ ↦ (0 : ℂ)) m = if m = 0 then 1 else 0 := fun m ↦ by
        cases m with
        | zero => simp
        | succ k' =>
          rw [measureFredholmTermC_def]
          have hmat : (Matrix.of fun i j : Fin (k' + 1) ↦ (0 : ℂ)) = 0 := rfl
          simp [hmat, Matrix.det_zero]
      have hsum_eq : (∑' m : ℕ, (-1 : ℂ) ^ m / (m.factorial : ℂ) *
          measureFredholmTermC (twBlockMeasIoc (-R) R) (fun _ _ ↦ (0 : ℂ)) m) =
          ∑' m : ℕ, if m = 0 then (1 : ℂ) else 0 := by
        congr 1; funext m; rw [hterm m]; split_ifs with hm <;> simp [hm]
      rw [hsum_eq, tsum_ite_eq]
    have hH0 : H 0 = 1 := by simp [H, hF0]
    simp [Q, hG0, hH0]
  have hQ_const : ∀ z ∈ Metric.ball (0 : ℂ) r₀, Q z = 1 := by
    let U₁ : Set ℂ := Metric.ball (1 : ℂ) 1
    let U₂ : Set ℂ := Metric.ball (-1 : ℂ) 1
    have hS₁ : IsOpen (Metric.ball (0 : ℂ) r₀ ∩ Q ⁻¹' U₁) :=
      hQ_cont.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
    have hS₂ : IsOpen (Metric.ball (0 : ℂ) r₀ ∩ Q ⁻¹' U₂) :=
      hQ_cont.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
    have hcov : Metric.ball (0 : ℂ) r₀ ⊆
        (Metric.ball (0 : ℂ) r₀ ∩ Q ⁻¹' U₁) ∪
          (Metric.ball (0 : ℂ) r₀ ∩ Q ⁻¹' U₂) := by
      intro z hz
      rcases hQ_pm z hz with h1 | h2
      · left; exact ⟨hz, by simp [U₁, h1]⟩
      · right; exact ⟨hz, by simp [U₂, h2]⟩
    have hdisj : Disjoint (Metric.ball (0 : ℂ) r₀ ∩ Q ⁻¹' U₁)
        (Metric.ball (0 : ℂ) r₀ ∩ Q ⁻¹' U₂) := by
      refine Set.disjoint_left.mpr fun z ⟨hz, hz1⟩ ⟨_, hz2⟩ ↦ ?_
      rcases hQ_pm z hz with h1 | h2
      · simp only [Set.mem_preimage, U₂, Metric.mem_ball, h1, Complex.dist_eq] at hz2
        norm_num at hz2
      · simp only [Set.mem_preimage, U₁, Metric.mem_ball, h2, Complex.dist_eq] at hz1
        norm_num at hz1
    have hne₁ : (Metric.ball (0 : ℂ) r₀ ∩ (Metric.ball (0 : ℂ) r₀ ∩ Q ⁻¹' U₁)).Nonempty :=
      ⟨0, h0_mem, h0_mem, by simp [U₁, hQ0]⟩
    have hsub := (convex_ball (0 : ℂ) r₀).isPreconnected.subset_left_of_subset_union hS₁ hS₂
      (by simpa [Set.inter_comm, Set.inter_left_comm, Set.inter_assoc] using
        hdisj.inter_left (Metric.ball 0 r₀))
      hcov hne₁
    intro z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) r₀ ∩ Q ⁻¹' U₁ := hsub hz
    rcases hQ_pm z hz with h1 | h2
    · exact h1
    · have hzU : Q z ∈ U₁ := hz1.2
      simp only [U₁, Metric.mem_ball, h2, Complex.dist_eq] at hzU
      norm_num at hzU
  intro z hz
  have hq := hQ_const z hz
  dsimp only [Q] at hq
  exact (div_eq_one_iff_eq (hH_ne z hz)).mp hq

end ProbabilityTheory

end
