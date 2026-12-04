module

public import PaperLib.Probability.LogSobolev.OttoReznikoffConditional

import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.LogSobolev.OttoReznikoff

import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Base Cases and Coupled Bivariate Gaussian Witnesses for Otto–Reznikoff

This module establishes base cases and domain-authentic `[Nontrivial]` optimality and boundary
witnesses for the global Otto–Reznikoff logarithmic Sobolev theorem
(`PaperLib.Probability.LogSobolev.OttoReznikoff`):

1. **Base cases `N = 0` and `N = 1`** (`logSobolevInequality_tilted_piLp_zero`,
   `logSobolevInequality_tilted_piLp_one`).
2. **Sharp coupled bivariate Gaussian LSI** (`logSobolevInequality_coupledGaussian2`,
   `not_logSobolevInequality_coupledGaussian2_lt`, `logSobolevInequality_coupledGaussian2_iff`):
   for `|b| < a`, the coupled bivariate Gaussian with Hamiltonian
   `H(x) = (a / 2) * (x 0 ^ 2 + x 1 ^ 2) - b * x 0 * x 1` satisfies
   `LogSobolevInequality C ↔ (a - |b|)⁻¹ ≤ C`.
3. **Diagonal-dominance boundary breakdown** (`not_integrable_exp_neg_coupledGaussian2_boundary`,
   `exists_nontrivial_ottoReznikoff_sharp_and_boundary`): at `a = b > 0`, the Boltzmann density
   fails integrability on `ℝ²`.

## Main declarations

* `MeasureTheory.Measure.logSobolevInequality_tilted_piLp_zero`
* `MeasureTheory.Measure.logSobolevInequality_tilted_piLp_one`
* `MeasureTheory.Measure.logSobolevInequality_coupledGaussian2`
* `MeasureTheory.Measure.not_logSobolevInequality_coupledGaussian2_lt`
* `MeasureTheory.Measure.logSobolevInequality_coupledGaussian2_iff`
* `MeasureTheory.Measure.not_integrable_exp_neg_coupledGaussian2_boundary`
* `MeasureTheory.Measure.exists_nontrivial_ottoReznikoff_sharp_and_boundary`
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Matrix MatrixOrder NNReal Topology

namespace MeasureTheory.Measure

section Witnesses

/-- **Base case `N = 0`**: on the trivial `0`-site Hilbert product
`PiLp 2 (fun _ : Fin 0 ↦ E)`, every tilted Gibbs probability measure satisfies
`LogSobolevInequality C` for every `C : ℝ`. -/
theorem logSobolevInequality_tilted_piLp_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Fin 0 → Measure E) [∀ i, SigmaFinite (ν i)]
    (β : ℝ) (H : (Fin 0 → E) → ℝ) (C : ℝ) :
    (((Measure.pi ν).tilted (fun x ↦ -β * H x)).map (WithLp.toLp 2)).LogSobolevInequality
      C := by
  have hne : NeZero (Measure.pi ν) := ⟨fun h ↦ by
    have hu : (Measure.pi ν) univ = 0 := by simp [h]
    rw [Measure.pi_univ] at hu
    simp at hu⟩
  have hfin : IsFiniteMeasure (Measure.pi ν) := ⟨by rw [Measure.pi_univ]; simp⟩
  have hint : Integrable (fun x ↦ Real.exp (-β * H x)) (Measure.pi ν) := Integrable.of_finite
  have _ : IsProbabilityMeasure ((Measure.pi ν).tilted (fun x ↦ -β * H x)) :=
    isProbabilityMeasure_tilted hint
  exact logSobolevInequality_of_subsingleton _ C

/-- **Base case `N = 1`**: for a single site (`N = 1`), the tilted Gibbs measure on
`PiLp 2 (fun _ : Fin 1 ↦ E)` satisfies `LogSobolevInequality lam⁻¹` directly from the
single-site conditional LSI. -/
theorem logSobolevInequality_tilted_piLp_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : Fin 1 → Measure E) [∀ i, SigmaFinite (ν i)] [∀ i, NeZero (ν i)]
    (β : ℝ) {H : (Fin 1 → E) → ℝ} (hH : ContDiff ℝ 2 H)
    (hH_int : Integrable (fun x ↦ Real.exp (-β * H x)) (Measure.pi ν))
    (hcond_int : ∀ (i : Fin 1) (x : Fin 1 → E),
      Integrable (fun y ↦ Real.exp (-β * H (Function.update x i y))) (ν i))
    {lam : ℝ} (hlam : 0 < lam)
    (hLSI : ∀ x : Fin 1 → E, (condGibbs ν β H 0 x).LogSobolevInequality lam⁻¹) :
    (((Measure.pi ν).tilted (fun x ↦ -β * H x)).map (WithLp.toLp 2)).LogSobolevInequality
      lam⁻¹ := by
  refine logSobolevInequality_tilted_piLp_of_ottoReznikoff ν β hH hH_int hcond_int
    (κ := fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ _ ↦ rfl)
    (fun _ i j hij _ _ ↦ (hij (Subsingleton.elim i j)).elim)
    (lam := fun _ ↦ lam) (fun _ ↦ hlam)
    (fun i x ↦ by rw [Subsingleton.elim i 0]; exact hLSI x) hlam ?_
  exact Matrix.smul_one_le_ottoReznikoff_of_rowSum_le (fun _ _ ↦ rfl) fun i ↦ by
    have hem : Finset.univ.erase i = ∅ := by ext j; simp [Subsingleton.elim j i]
    rw [hem, Finset.sum_empty, add_zero]

private lemma tilted_volume_quadratic_eq_gaussianReal {a m : ℝ} (ha : 0 < a) :
    (volume : Measure ℝ).tilted (fun y : ℝ ↦ -(a / 2) * (y - m) ^ 2) =
      gaussianReal m ⟨a⁻¹, inv_nonneg.mpr ha.le⟩ := by
  let v : ℝ≥0 := ⟨a⁻¹, inv_nonneg.mpr ha.le⟩
  have hv_ne : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    exact (inv_pos.mpr ha).ne' this
  have hv_pos : (0 : ℝ) < v := inv_pos.mpr ha
  have hpdf_eq (y : ℝ) :
      gaussianPDFReal m v y = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(a / 2) * (y - m) ^ 2) := by
    rw [gaussianPDFReal_def]
    dsimp only
    rw [show (v : ℝ) = a⁻¹ from rfl,
      show -(y - m) ^ 2 / (2 * a⁻¹) = -(a / 2) * (y - m) ^ 2 by field_simp [ha.ne']]
  have hint_pdf : ∫ y : ℝ, gaussianPDFReal m v y ∂volume = 1 :=
    integral_gaussianPDFReal_eq_one m hv_ne
  have hint_exp : ∫ y : ℝ, Real.exp (-(a / 2) * (y - m) ^ 2) ∂volume =
      Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    have h1 : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        ∫ y : ℝ, Real.exp (-(a / 2) * (y - m) ^ 2) ∂volume = 1 := by
      rw [← integral_const_mul]
      simpa only [← hpdf_eq] using hint_pdf
    have hsq_pos : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    calc ∫ y : ℝ, Real.exp (-(a / 2) * (y - m) ^ 2) ∂volume
        = Real.sqrt (2 * Real.pi * (v : ℝ)) *
            ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
              ∫ y : ℝ, Real.exp (-(a / 2) * (y - m) ^ 2) ∂volume) := by
          rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]
      _ = Real.sqrt (2 * Real.pi * (v : ℝ)) := by rw [h1, mul_one]
  rw [gaussianReal_of_var_ne_zero m hv_ne, Measure.tilted, hint_exp]
  congr 1; ext y
  rw [gaussianPDF_def]; dsimp only
  rw [hpdf_eq y, div_eq_inv_mul]

private def rot45 :
    PiLp 2 (fun _ : Fin 2 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
  LinearIsometryEquiv.ofBounds
    ({ toFun := fun x ↦ WithLp.toLp 2
          ![(x 0 + x 1) / Real.sqrt 2, (x 0 - x 1) / Real.sqrt 2]
       map_add' := fun x y ↦ by
         ext i; fin_cases i <;> simp [add_div] <;> ring
       map_smul' := fun c x ↦ by
         ext i; fin_cases i <;> simp <;> ring
       invFun := fun x ↦ WithLp.toLp 2
          ![(x 0 + x 1) / Real.sqrt 2, (x 0 - x 1) / Real.sqrt 2]
       left_inv := fun x ↦ by
         ext i; fin_cases i <;>
         · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
           have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
           field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
           rw [hsq]; ring
       right_inv := fun x ↦ by
         ext i; fin_cases i <;>
         · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
           have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
           field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
           rw [hsq]; ring } :
      PiLp 2 (fun _ : Fin 2 ↦ ℝ) ≃ₗ[ℝ] PiLp 2 (fun _ : Fin 2 ↦ ℝ))
    (fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      rw [div_pow, div_pow, hsq]; linarith)
    (fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [LinearEquiv.coe_symm_mk, Fin.sum_univ_two, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      rw [div_pow, div_pow, hsq]; linarith)

private lemma map_rot45_coupledGaussian2 {a b : ℝ} (hab : |b| < a) :
    (((Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).tilted
        (fun x ↦ -((a / 2) * (x 0 ^ 2 + x 1 ^ 2) - b * x 0 * x 1))).map
      (WithLp.toLp 2)).map rot45 =
      (Measure.pi
        ![gaussianReal 0 ⟨(a - b)⁻¹, inv_nonneg.mpr (by linarith [(abs_lt.mp hab).2])⟩,
          gaussianReal 0 ⟨(a + b)⁻¹, inv_nonneg.mpr (by linarith [(abs_lt.mp hab).1])⟩]).map
        (WithLp.toLp 2) := by
  have ha_sub : 0 < a - b := by linarith [(abs_lt.mp hab).2]
  have ha_add : 0 < a + b := by linarith [(abs_lt.mp hab).1]
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ -((a / 2) * (x 0 ^ 2 + x 1 ^ 2) - b * x 0 * x 1)
  let g : (Fin 2 → ℝ) → ℝ := fun z ↦ -((a - b) / 2) * z 0 ^ 2 + -((a + b) / 2) * z 1 ^ 2
  let eLp :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toHomeomorph.toMeasurableEquiv
  let ψ : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    (eLp.symm.trans rot45.toHomeomorph.toMeasurableEquiv).trans eLp
  have hψ_mp : MeasurePreserving ψ (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) := by
    have h1 : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ))
        (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) volume :=
      PiLp.volume_preserving_toLp (Fin 2)
    have h2 : MeasurePreserving
        (rot45 : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ)) volume volume :=
      rot45.measurePreserving
    have h3 : MeasurePreserving (WithLp.ofLp : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → (Fin 2 → ℝ))
        volume (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) :=
      PiLp.volume_preserving_ofLp (Fin 2)
    exact (h3.comp (h2.comp h1))
  have hψ_symm (z : Fin 2 → ℝ) :
      ψ.symm z 0 = (z 0 + z 1) / Real.sqrt 2 ∧
      ψ.symm z 1 = (z 0 - z 1) / Real.sqrt 2 := by
    let w : Fin 2 → ℝ := ![(z 0 + z 1) / Real.sqrt 2, (z 0 - z 1) / Real.sqrt 2]
    have heq : ψ w = z := by
      ext i
      change ![(w 0 + w 1) / Real.sqrt 2, (w 0 - w 1) / Real.sqrt 2] i = z i
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, w, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two] <;> rw [hsq] <;> ring
    have hinv : ψ.symm z = w := by rw [← heq, ψ.symm_apply_apply]
    rw [hinv]
    simp [w]
  have hfg (z : Fin 2 → ℝ) : f (ψ.symm z) = g z := by
    obtain ⟨hz0, hz1⟩ := hψ_symm z
    dsimp only [f, g]
    rw [hz0, hz1]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
    rw [hsq]; ring
  have hmap_tilted :
      ((Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).tilted f).map ψ =
        (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).tilted g := by
    have hcomp : f = g ∘ ψ :=
      funext fun x ↦ by rw [Function.comp_apply, ← hfg (ψ x), ψ.symm_apply_apply]
    rw [Measure.tilted, Measure.tilted]
    have hint_eq : ∫ x, Real.exp (f x) ∂(Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) =
        ∫ z, Real.exp (g z) ∂(Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) := by
      rw [hcomp]
      exact hψ_mp.integral_comp' (g := fun z ↦ Real.exp (g z))
    rw [hint_eq]
    ext s hs
    rw [Measure.map_apply ψ.measurable hs, withDensity_apply _ (ψ.measurable hs),
      withDensity_apply _ hs, hcomp]
    exact hψ_mp.setLIntegral_comp_preimage_emb ψ.measurableEmbedding
      (fun z ↦ ENNReal.ofReal (Real.exp (g z) /
        ∫ w, Real.exp (g w) ∂(Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)))) s
  have htilted_g :
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).tilted g =
        Measure.pi ![gaussianReal 0 ⟨(a - b)⁻¹, inv_nonneg.mpr ha_sub.le⟩,
          gaussianReal 0 ⟨(a + b)⁻¹, inv_nonneg.mpr ha_add.le⟩] := by
    let f₀ : ℝ → ℝ := fun y ↦ -((a - b) / 2) * y ^ 2
    let f₁ : ℝ → ℝ := fun y ↦ -((a + b) / 2) * y ^ 2
    have h0 : (volume : Measure ℝ).tilted f₀ =
        gaussianReal 0 ⟨(a - b)⁻¹, inv_nonneg.mpr ha_sub.le⟩ := by
      simpa [f₀] using tilted_volume_quadratic_eq_gaussianReal (m := 0) ha_sub
    have h1 : (volume : Measure ℝ).tilted f₁ =
        gaussianReal 0 ⟨(a + b)⁻¹, inv_nonneg.mpr ha_add.le⟩ := by
      simpa [f₁] using tilted_volume_quadratic_eq_gaussianReal (m := 0) ha_add
    have hf_prod : (fun z : Fin 2 → ℝ ↦ Real.exp (g z)) =
        fun z ↦ ∏ i : Fin 2, Real.exp ((![f₀, f₁] i) (z i)) := by
      ext z
      simp only [g, f₀, f₁, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← Real.exp_add]
    have hint₀ : Integrable (fun y ↦ Real.exp (f₀ y)) (volume : Measure ℝ) := by
      have : (fun y : ℝ ↦ Real.exp (f₀ y)) =
          fun y ↦ Real.exp (-((a - b) / 2) * y ^ 2) := rfl
      rw [this]; exact integrable_exp_neg_mul_sq (by positivity)
    have hint₁ : Integrable (fun y ↦ Real.exp (f₁ y)) (volume : Measure ℝ) := by
      have : (fun y : ℝ ↦ Real.exp (f₁ y)) =
          fun y ↦ Real.exp (-((a + b) / 2) * y ^ 2) := rfl
      rw [this]; exact integrable_exp_neg_mul_sq (by positivity)
    have hZ0_pos : 0 < ∫ y, Real.exp (f₀ y) ∂(volume : Measure ℝ) :=
      integral_pos_of_integrable_nonneg_ne_zero (by fun_prop) hint₀
        (fun y ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
    have hZ1_pos : 0 < ∫ y, Real.exp (f₁ y) ∂(volume : Measure ℝ) :=
      integral_pos_of_integrable_nonneg_ne_zero (by fun_prop) hint₁
        (fun y ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
    have hZ_eq : ∫ z, Real.exp (g z) ∂(Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) =
        (∫ y, Real.exp (f₀ y) ∂(volume : Measure ℝ)) *
          (∫ y, Real.exp (f₁ y) ∂(volume : Measure ℝ)) := by
      rw [hf_prod, integral_fintype_prod_eq_prod (f := fun i y ↦ Real.exp ((![f₀, f₁] i) y))]
      simp [Fin.prod_univ_two]
    let Z₀ := ∫ y, Real.exp (f₀ y) ∂(volume : Measure ℝ)
    let Z₁ := ∫ y, Real.exp (f₁ y) ∂(volume : Measure ℝ)
    let ρ : Fin 2 → ℝ → ℝ≥0∞ := fun i y ↦
      ENNReal.ofReal (Real.exp ((![f₀, f₁] i) y) / (![Z₀, Z₁] i))
    have h0' : (volume : Measure ℝ).withDensity (ρ 0) =
        gaussianReal 0 ⟨(a - b)⁻¹, inv_nonneg.mpr ha_sub.le⟩ := h0
    have h1' : (volume : Measure ℝ).withDensity (ρ 1) =
        gaussianReal 0 ⟨(a + b)⁻¹, inv_nonneg.mpr ha_add.le⟩ := h1
    have hρ_meas (i : Fin 2) : Measurable (ρ i) := by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, ρ, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        fun_prop
    have hsf : ∀ i : Fin 2, SigmaFinite ((volume : Measure ℝ).withDensity (ρ i)) :=
      fun i ↦ by
      fin_cases i
      · rw [Fin.zero_eta, h0']
        have := instIsProbabilityMeasureGaussianReal 0 ⟨(a - b)⁻¹, inv_nonneg.mpr ha_sub.le⟩
        infer_instance
      · rw [Fin.mk_one, h1']
        have := instIsProbabilityMeasureGaussianReal 0 ⟨(a + b)⁻¹, inv_nonneg.mpr ha_add.le⟩
        infer_instance
    have hpi := TauCeti.pi_withDensity (fun _ : Fin 2 ↦ (volume : Measure ℝ)) hρ_meas
    have hmeas_eq :
        (![gaussianReal 0 ⟨(a - b)⁻¹, inv_nonneg.mpr ha_sub.le⟩,
            gaussianReal 0 ⟨(a + b)⁻¹, inv_nonneg.mpr ha_add.le⟩] : Fin 2 → Measure ℝ) =
          fun i ↦ (volume : Measure ℝ).withDensity (ρ i) := funext fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact h0'.symm
      · simp only [Fin.mk_one, Matrix.cons_val_one]; exact h1'.symm
    rw [hmeas_eq, hpi, Measure.tilted, hZ_eq]
    congr 1; ext z
    rw [Fin.prod_univ_two]
    change ENNReal.ofReal (Real.exp (g z) / (Z₀ * Z₁)) =
      ENNReal.ofReal (Real.exp (f₀ (z 0)) / Z₀) * ENNReal.ofReal (Real.exp (f₁ (z 1)) / Z₁)
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ0_pos.le)]
    congr 1; dsimp [g, f₀, f₁]; rw [Real.exp_add]; ring
  have hcomp_map :
      (((Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).tilted f).map (WithLp.toLp 2)).map
        rot45 =
        ((((Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).tilted f).map ψ).map
          (WithLp.toLp 2)) := by
    rw [Measure.map_map rot45.continuous.measurable (WithLp.measurable_toLp 2 _),
      Measure.map_map (WithLp.measurable_toLp 2 _) ψ.measurable]
    rfl
  rw [hcomp_map, hmap_tilted, htilted_g]

/-- **Exact coupled bivariate Gaussian LSI via Otto–Reznikoff**: for `|b| < a`, the coupled
bivariate Gaussian measure with Hamiltonian
`H(x) = (a / 2) * (x 0 ^ 2 + x 1 ^ 2) - b * x 0 * x 1` satisfies
`LogSobolevInequality (a - |b|)⁻¹`, obtained directly from
`logSobolevInequality_tilted_piLp_of_ottoReznikoff`. -/
theorem logSobolevInequality_coupledGaussian2 {a b : ℝ} (hab : |b| < a) :
    (((Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).tilted
        (fun x ↦ -((a / 2) * (x 0 ^ 2 + x 1 ^ 2) - b * x 0 * x 1))).map
      (WithLp.toLp 2)).LogSobolevInequality (a - |b|)⁻¹ := by
  have ha : 0 < a := (abs_nonneg b).trans_lt hab
  have hc : 0 < a - |b| := sub_pos.mpr hab
  let H : (Fin 2 → ℝ) → ℝ := fun x ↦ (a / 2) * (x 0 ^ 2 + x 1 ^ 2) - b * x 0 * x 1
  have hH_eq : (fun x : Fin 2 → ℝ ↦ -((a / 2) * (x 0 ^ 2 + x 1 ^ 2) - b * x 0 * x 1)) =
      fun x ↦ -(1 : ℝ) * H x := by ext x; dsimp [H]; ring
  rw [hH_eq]
  have hp0c : ContDiff ℝ 2 (fun x : Fin 2 → ℝ ↦ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hp1c : ContDiff ℝ 2 (fun x : Fin 2 → ℝ ↦ x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  have hH : ContDiff ℝ 2 H :=
    (contDiff_const.mul ((hp0c.pow 2).add (hp1c.pow 2))).sub ((contDiff_const.mul hp0c).mul hp1c)
  have hH_int : Integrable (fun x : Fin 2 → ℝ ↦ Real.exp (-(1 : ℝ) * H x))
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) := by
    have hprod : Integrable (fun x : Fin 2 → ℝ ↦
        ∏ i : Fin 2, Real.exp (-((a - |b|) / 2) * x i ^ 2))
        (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) :=
      Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by positivity)
    refine hprod.mono'
      (Real.continuous_exp.comp (continuous_const.mul hH.continuous)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Fin.prod_univ_two, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    dsimp [H]
    have h1 : b * x 0 * x 1 ≤ |b| * ((x 0 ^ 2 + x 1 ^ 2) / 2) := by
      have h2 : |x 0 * x 1| ≤ (x 0 ^ 2 + x 1 ^ 2) / 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]
      calc b * x 0 * x 1 ≤ |b * (x 0 * x 1)| := by rw [mul_assoc]; exact le_abs_self _
        _ = |b| * |x 0 * x 1| := abs_mul _ _
        _ ≤ |b| * ((x 0 ^ 2 + x 1 ^ 2) / 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg b)
    linarith
  have hcond_eq (i : Fin 2) (x : Fin 2 → ℝ) :
      condGibbs (fun _ : Fin 2 ↦ (volume : Measure ℝ)) 1 H i x =
        gaussianReal ((b / a) * x (1 - i)) ⟨a⁻¹, inv_nonneg.mpr ha.le⟩ := by
    rw [condGibbs_def]
    have hupd : (fun y : ℝ ↦ -(1 : ℝ) * H (Function.update x i y)) =
        fun y ↦ -(a / 2) * (y - (b / a) * x (1 - i)) ^ 2 +
          (((b ^ 2 / (2 * a) - a / 2) * x (1 - i) ^ 2)) := by
      ext y
      fin_cases i <;>
        · dsimp [H]
          simp only [Fin.isValue, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          field_simp [ha.ne']; ring
    rw [hupd, tilted_add_const, tilted_volume_quadratic_eq_gaussianReal ha]
  have hcond_int (i : Fin 2) (x : Fin 2 → ℝ) :
      Integrable (fun y : ℝ ↦ Real.exp (-(1 : ℝ) * H (Function.update x i y)))
        (volume : Measure ℝ) := by
    have hupd : (fun y : ℝ ↦ Real.exp (-(1 : ℝ) * H (Function.update x i y))) =
        fun y ↦ Real.exp (((b ^ 2 / (2 * a) - a / 2) * x (1 - i) ^ 2)) *
          Real.exp (-(a / 2) * (y - (b / a) * x (1 - i)) ^ 2) := by
      ext y; rw [← Real.exp_add]; congr 1
      fin_cases i <;>
        · dsimp [H]
          simp only [Fin.isValue, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          field_simp [ha.ne']; ring
    rw [hupd]
    exact ((integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).comp_sub_right
      ((b / a) * x (1 - i))).const_mul _
  have hcond_LSI (i : Fin 2) (x : Fin 2 → ℝ) :
      (condGibbs (fun _ : Fin 2 ↦ (volume : Measure ℝ)) 1 H i x).LogSobolevInequality
        a⁻¹ := by
    rw [hcond_eq i x]
    exact ProbabilityTheory.logSobolevInequality_gaussianReal _ _
  let κ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ |b|
  have hcross (x : Fin 2 → ℝ) (i j : Fin 2) (hij : i ≠ j) (u v : ℝ) :
      ‖fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)‖ ≤
        κ i j * ‖u‖ * ‖v‖ := by
    have hV : ContDiff ℝ 2 (fun y : ℝ ↦ (a / 2) * y ^ 2) :=
      contDiff_const.mul (contDiff_id.pow 2)
    have hH_split :
        H = fun z ↦ (a / 2) * z 0 ^ 2 + (a / 2) * z 1 ^ 2 + (-b) * (z 0 * z 1) := by
      ext z; dsimp [H]; ring
    have hp0 : ContDiff ℝ 2 (fun z : Fin 2 → ℝ ↦ (a / 2) * z 0 ^ 2) := hV.comp hp0c
    have hp1 : ContDiff ℝ 2 (fun z : Fin 2 → ℝ ↦ (a / 2) * z 1 ^ 2) := hV.comp hp1c
    have hp01 : ContDiff ℝ 2 (fun z : Fin 2 → ℝ ↦ (-b) * (z 0 * z 1)) :=
      contDiff_const.mul (hp0c.mul hp1c)
    have hfd1 : fderiv ℝ H = fun z ↦
        fderiv ℝ (fun w : Fin 2 → ℝ ↦ (a / 2) * w 0 ^ 2) z +
        fderiv ℝ (fun w : Fin 2 → ℝ ↦ (a / 2) * w 1 ^ 2) z +
        fderiv ℝ (fun w : Fin 2 → ℝ ↦ (-b) * (w 0 * w 1)) z := funext fun z ↦ by
      rw [hH_split]
      exact (((hp0.differentiable (by simp) z).hasFDerivAt.add
        (hp1.differentiable (by simp) z).hasFDerivAt).add
        (hp01.differentiable (by simp) z).hasFDerivAt).fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ H) x =
        fderiv ℝ (fderiv ℝ (fun w : Fin 2 → ℝ ↦ (a / 2) * w 0 ^ 2)) x +
        fderiv ℝ (fderiv ℝ (fun w : Fin 2 → ℝ ↦ (a / 2) * w 1 ^ 2)) x +
        fderiv ℝ (fderiv ℝ (fun w : Fin 2 → ℝ ↦ (-b) * (w 0 * w 1))) x := by
      rw [hfd1]
      have hd0 :
          DifferentiableAt ℝ (fderiv ℝ (fun w : Fin 2 → ℝ ↦ (a / 2) * w 0 ^ 2)) x :=
        ((contDiff_succ_iff_fderiv.mp hp0).2.2.differentiable one_ne_zero) x
      have hd1 :
          DifferentiableAt ℝ (fderiv ℝ (fun w : Fin 2 → ℝ ↦ (a / 2) * w 1 ^ 2)) x :=
        ((contDiff_succ_iff_fderiv.mp hp1).2.2.differentiable one_ne_zero) x
      have hd01 :
          DifferentiableAt ℝ (fderiv ℝ (fun w : Fin 2 → ℝ ↦ (-b) * (w 0 * w 1))) x :=
        ((contDiff_succ_iff_fderiv.mp hp01).2.2.differentiable one_ne_zero) x
      exact ((hd0.hasFDerivAt.add hd1.hasFDerivAt).add hd01.hasFDerivAt).fderiv
    have hev0 (k : Fin 2) :
        fderiv ℝ (fderiv ℝ (fun z : Fin 2 → ℝ ↦ (a / 2) * z k ^ 2)) x
          (Pi.single i u) (Pi.single j v) = 0 := by
      let proj : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
      have hV' : DifferentiableAt ℝ (fderiv ℝ (fun y : ℝ ↦ (a / 2) * y ^ 2)) (proj x) :=
        ((contDiff_succ_iff_fderiv.mp hV).2.2.differentiable one_ne_zero) (proj x)
      have hf1 : fderiv ℝ (fun z : Fin 2 → ℝ ↦ (a / 2) * z k ^ 2) =
          fun z ↦ (fderiv ℝ (fun y : ℝ ↦ (a / 2) * y ^ 2) (proj z)).comp proj :=
        funext fun z ↦
          ((hV.differentiable (by simp) (proj z)).hasFDerivAt.comp z proj.hasFDerivAt).fderiv
      have hf2 : fderiv ℝ (fderiv ℝ (fun z : Fin 2 → ℝ ↦ (a / 2) * z k ^ 2)) x =
          ((ContinuousLinearMap.compL ℝ (Fin 2 → ℝ) ℝ ℝ).flip proj).comp
            ((fderiv ℝ (fderiv ℝ (fun y : ℝ ↦ (a / 2) * y ^ 2)) (proj x)).comp proj) := by
        rw [hf1]
        exact
          (((ContinuousLinearMap.compL ℝ (Fin 2 → ℝ) ℝ ℝ).flip proj).hasFDerivAt.comp x
            (hV'.hasFDerivAt.comp x proj.hasFDerivAt)).fderiv
      rw [hf2]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, proj, ContinuousLinearMap.proj_apply]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
    rw [hfd2]
    simp only [add_apply, hev0 0, hev0 1, zero_add]
    have hprod_eval :
        fderiv ℝ (fderiv ℝ (fun w : Fin 2 → ℝ ↦ (-b) * (w 0 * w 1))) x
            (Pi.single i u) (Pi.single j v) = -b * u * v := by
      let W₀ : ℝ × ℝ → ℝ := fun p ↦ (-b) * (p.1 * p.2)
      have hW₀ : ContDiff ℝ 2 W₀ := contDiff_const.mul (contDiff_fst.mul contDiff_snd)
      let P : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
        (ContinuousLinearMap.proj (0 : Fin 2)).prod (ContinuousLinearMap.proj (1 : Fin 2))
      have hW₀_p : fderiv ℝ (fderiv ℝ (fun w : Fin 2 → ℝ ↦ W₀ (w 0, w 1))) x
          (Pi.single i u) (Pi.single j v) =
          fderiv ℝ (fderiv ℝ W₀) (x 0, x 1)
            ((Pi.single i u : Fin 2 → ℝ) 0, (Pi.single i u : Fin 2 → ℝ) 1)
            ((Pi.single j v : Fin 2 → ℝ) 0, (Pi.single j v : Fin 2 → ℝ) 1) := by
        have h1 : fderiv ℝ (fun w : Fin 2 → ℝ ↦ W₀ (w 0, w 1)) =
            fun w ↦ (fderiv ℝ W₀ (P w)).comp P := funext fun w ↦
          ((hW₀.differentiable (by simp) (P w)).hasFDerivAt.comp w P.hasFDerivAt).fderiv
        have hW' : DifferentiableAt ℝ (fderiv ℝ W₀) (P x) :=
          ((contDiff_succ_iff_fderiv.mp hW₀).2.2.differentiable one_ne_zero) (P x)
        have h2 : fderiv ℝ (fderiv ℝ (fun w : Fin 2 → ℝ ↦ W₀ (w 0, w 1))) x =
            ((ContinuousLinearMap.compL ℝ (Fin 2 → ℝ) (ℝ × ℝ) ℝ).flip P).comp
              ((fderiv ℝ (fderiv ℝ W₀) (P x)).comp P) := by
          rw [h1]
          exact
            (((ContinuousLinearMap.compL ℝ (Fin 2 → ℝ) (ℝ × ℝ) ℝ).flip
              P).hasFDerivAt.comp x (hW'.hasFDerivAt.comp x P.hasFDerivAt)).fderiv
        rw [h2]; simp [P]
      rw [show (fun w : Fin 2 → ℝ ↦ (-b) * (w 0 * w 1)) = fun w ↦ W₀ (w 0, w 1) from rfl,
        hW₀_p]
      have hW₀_fd1 : fderiv ℝ W₀ = fun p ↦
          (-b * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-b * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ := funext fun p ↦ by
        have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).mul
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))).const_mul (-b)
        convert h1.fderiv using 1
        ext <;> simp
      have hW₀_fd2 : fderiv ℝ (fderiv ℝ W₀) (x 0, x 1) =
          ((-b) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          ((-b) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
            (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
        rw [hW₀_fd1]
        have h1 :=
          ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x 0, x 1))).const_mul
            (-b)).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)
        have h2 :=
          ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x 0, x 1))).const_mul
            (-b)).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)
        exact (h1.add h2).fderiv
      rw [hW₀_fd2]
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simp
      · simp
      · exact (hij rfl).elim
    rw [hprod_eval, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
    simp [κ, Real.norm_eq_abs]
  have hA : (a - |b|) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      Matrix.ottoReznikoff |(1 : ℝ)| (fun _ ↦ a) κ := by
    refine Matrix.smul_one_le_ottoReznikoff_of_rowSum_le (fun _ _ ↦ rfl) fun i ↦ ?_
    fin_cases i
    · have h01 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      simp only [Fin.zero_eta]; rw [h01]; simp [κ]
    · have h10 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      simp only [Fin.mk_one]; rw [h10]; simp [κ]
  exact logSobolevInequality_tilted_piLp_of_ottoReznikoff (fun _ ↦ volume) 1 hH hH_int hcond_int
    (fun _ _ ↦ abs_nonneg b) (fun _ _ ↦ rfl) hcross (fun _ ↦ ha) hcond_LSI hc hA

/-- **Sharpness of the Otto–Reznikoff constant on the coupled bivariate Gaussian**: for `|b| < a`
and any `C < (a - |b|)⁻¹`, the coupled bivariate Gaussian fails `LogSobolevInequality C`. -/
theorem not_logSobolevInequality_coupledGaussian2_lt {a b C : ℝ} (hab : |b| < a)
    (hC : C < (a - |b|)⁻¹) :
    ¬(((Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).tilted
        (fun x ↦ -((a / 2) * (x 0 ^ 2 + x 1 ^ 2) - b * x 0 * x 1))).map
      (WithLp.toLp 2)).LogSobolevInequality C := by
  intro hLSI
  have hrot := hLSI.map_linearIsometryEquiv rot45
  rw [map_rot45_coupledGaussian2 hab] at hrot
  have _ : ∀ i : Fin 2, IsProbabilityMeasure
      (![gaussianReal 0 ⟨(a - b)⁻¹, inv_nonneg.mpr (by linarith [(abs_lt.mp hab).2])⟩,
        gaussianReal 0 ⟨(a + b)⁻¹, inv_nonneg.mpr (by linarith [(abs_lt.mp hab).1])⟩] i) :=
    fun i ↦ by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        exact instIsProbabilityMeasureGaussianReal _ _
  have h0 := hrot.of_piLp (0 : Fin 2)
  have h1 := hrot.of_piLp (1 : Fin 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hle0 : (a - b)⁻¹ ≤ C :=
    (ProbabilityTheory.logSobolevInequality_gaussianReal_iff _ _).mp h0
  have hle1 : (a + b)⁻¹ ≤ C :=
    (ProbabilityTheory.logSobolevInequality_gaussianReal_iff _ _).mp h1
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb] at hC; linarith
  · rw [abs_of_nonpos hb, sub_neg_eq_add] at hC; linarith

/-- **Exact characterization of the LSI constant for the coupled bivariate Gaussian**: for
`|b| < a`, `μ_{a,b}.LogSobolevInequality C ↔ (a - |b|)⁻¹ ≤ C`. -/
theorem logSobolevInequality_coupledGaussian2_iff {a b C : ℝ} (hab : |b| < a) :
    (((Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).tilted
        (fun x ↦ -((a / 2) * (x 0 ^ 2 + x 1 ^ 2) - b * x 0 * x 1))).map
      (WithLp.toLp 2)).LogSobolevInequality C ↔ (a - |b|)⁻¹ ≤ C :=
  ⟨fun h ↦ not_lt.mp fun hlt ↦ not_logSobolevInequality_coupledGaussian2_lt hab hlt h,
   fun h ↦ (logSobolevInequality_coupledGaussian2 hab).mono h⟩

/-- **Diagonal-dominance boundary breakdown (`b = a`)**: at the Otto–Reznikoff spectral-margin
boundary `b = a > 0`, the Boltzmann weight
`exp (-((a / 2) * (x 0 ^ 2 + x 1 ^ 2) - a * x 0 * x 1))` equals
`exp (-(a / 2) * (x 0 - x 1) ^ 2)` and fails integrability on `ℝ²` (infinite mass along the
diagonal), reflecting the blow-up `(a - b)⁻¹ → +∞` as `b → a⁻`. -/
theorem not_integrable_exp_neg_coupledGaussian2_boundary {a : ℝ} (ha : 0 < a) :
    ¬Integrable (fun x : Fin 2 → ℝ ↦
        Real.exp (-((a / 2) * (x 0 ^ 2 + x 1 ^ 2) - a * x 0 * x 1)))
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) := by
  intro hint
  let s : Set (Fin 2 → ℝ) := {x | |x 0 - x 1| ≤ 1}
  have hs_meas : MeasurableSet s :=
    (isClosed_le ((continuous_apply 0).sub (continuous_apply 1)).abs
      continuous_const).measurableSet
  have hlow (x : Fin 2 → ℝ) (hx : x ∈ s) :
      Real.exp (-(a / 2)) ≤ Real.exp (-((a / 2) * (x 0 ^ 2 + x 1 ^ 2) - a * x 0 * x 1)) := by
    refine Real.exp_le_exp.mpr ?_
    have hx' : |x 0 - x 1| ≤ 1 := hx
    have hsq : (x 0 - x 1) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa using pow_le_pow_left₀ (abs_nonneg _) hx' 2
    have heq :
        (a / 2) * (x 0 ^ 2 + x 1 ^ 2) - a * x 0 * x 1 = (a / 2) * (x 0 - x 1) ^ 2 := by ring
    rw [heq]; nlinarith
  have hfin : (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) s < ⊤ := by
    have hlint := hint.hasFiniteIntegral
    rw [HasFiniteIntegral] at hlint
    have hle : ENNReal.ofReal (Real.exp (-(a / 2))) *
          (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) s ≤
        ∫⁻ x, ‖Real.exp (-((a / 2) * (x 0 ^ 2 + x 1 ^ 2) - a * x 0 * x 1))‖ₑ
          ∂(Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) := by
      calc ENNReal.ofReal (Real.exp (-(a / 2))) *
            (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) s
          = ∫⁻ _ in s, ENNReal.ofReal (Real.exp (-(a / 2)))
              ∂(Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ x in s, ‖Real.exp (-((a / 2) * (x 0 ^ 2 + x 1 ^ 2) - a * x 0 * x 1))‖ₑ
              ∂(Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) :=
            setLIntegral_mono' hs_meas fun x hx ↦ by
              rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
              exact ENNReal.ofReal_le_ofReal (hlow x hx)
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have hlt := lt_of_le_of_lt hle hlint
    have hpos : ENNReal.ofReal (Real.exp (-(a / 2))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    by_contra htop
    rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.mul_top hpos] at hlt
    exact lt_irrefl ⊤ hlt
  have hboxes (n : ℕ) :
      Set.univ.pi (fun _ : Fin 2 ↦ Ico (n : ℝ) ((n : ℝ) + 1)) ⊆ s := fun x hx ↦ by
    rcases Set.mem_Ico.mp (hx 0 (mem_univ 0)) with ⟨h0l, h0u⟩
    rcases Set.mem_Ico.mp (hx 1 (mem_univ 1)) with ⟨h1l, h1u⟩
    exact abs_le.mpr
      ⟨(by ring : -(1 : ℝ) = (n : ℝ) - ((n : ℝ) + 1)).symm ▸ sub_le_sub h0l h1u.le,
       (sub_le_sub h0u.le h1l).trans_eq (by ring)⟩
  have hdisj : Pairwise fun m n : ℕ ↦ Disjoint
      (Set.univ.pi (fun _ : Fin 2 ↦ Ico (m : ℝ) ((m : ℝ) + 1)))
      (Set.univ.pi (fun _ : Fin 2 ↦ Ico (n : ℝ) ((n : ℝ) + 1))) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro x hxm hxn
    rcases Set.mem_Ico.mp (hxm 0 (mem_univ 0)) with ⟨hm0, hm1⟩
    rcases Set.mem_Ico.mp (hxn 0 (mem_univ 0)) with ⟨hn0, hn1⟩
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  have hunion_le : ∑' n : ℕ, (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
      (Set.univ.pi (fun _ : Fin 2 ↦ Ico (n : ℝ) ((n : ℝ) + 1))) ≤
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) s := by
    rw [← measure_iUnion hdisj fun n ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico]
    exact measure_mono (iUnion_subset hboxes)
  have hterm (n : ℕ) : (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
      (Set.univ.pi (fun _ : Fin 2 ↦ Ico (n : ℝ) ((n : ℝ) + 1))) = 1 := by
    rw [Measure.pi_pi]
    simp [Real.volume_Ico]
  simp_rw [hterm] at hunion_le
  have htop : (∑' _ : ℕ, (1 : ℝ≥0∞)) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  rw [htop] at hunion_le
  exact not_lt.mpr hunion_le hfin

/-- **Combined `[Nontrivial]` sharpness & boundary witness for Otto–Reznikoff**: for `a = 2`,
`b = 1` the coupled bivariate Gaussian satisfies `LogSobolevInequality 1` and fails
`LogSobolevInequality C` for all `C < 1`, whereas at the diagonal-dominance boundary `a = b = 1`
the Gibbs weight is not integrable. -/
theorem exists_nontrivial_ottoReznikoff_sharp_and_boundary :
    (let μ := ((Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).tilted
        (fun x ↦ -((2 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) - 1 * x 0 * x 1))).map (WithLp.toLp 2);
      μ.LogSobolevInequality 1 ∧ ∀ C < 1, ¬μ.LogSobolevInequality C) ∧
    ¬Integrable (fun x : Fin 2 → ℝ ↦
        Real.exp (-((1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) - 1 * x 0 * x 1)))
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) := by
  have hab : |(1 : ℝ)| < 2 := by norm_num
  have hval : ((2 : ℝ) - |(1 : ℝ)|)⁻¹ = 1 := by norm_num
  refine ⟨⟨?_, fun C hC ↦ ?_⟩, not_integrable_exp_neg_coupledGaussian2_boundary one_pos⟩
  · have h := logSobolevInequality_coupledGaussian2 hab
    rw [hval] at h
    simpa only [div_self (two_ne_zero (α := ℝ)), one_mul] using h
  · have h := not_logSobolevInequality_coupledGaussian2_lt hab (C := C) (by rwa [hval])
    simpa only [div_self (two_ne_zero (α := ℝ)), one_mul] using h

end Witnesses

end MeasureTheory.Measure
