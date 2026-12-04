module

public import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckPDE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Instantaneous Entropy Production, Positive-Time Balance, and Dissipation Measurability

This module derives the instantaneous relative-entropy production identity
`∫ (L_s^* ρ_s)(y) log(f_s(y)) dy = -(scale / 2) E_diss(f_s) + scale * (forcing + thermal flux)`
for every `s > 0`, integrates it via the Fundamental Theorem of Calculus and Fubini's theorem to
obtain the exact positive-time relative-entropy balance on `[ε, t]` (`0 < ε ≤ t`), and proves
`AEStronglyMeasurable` on `[0, t]` of the coordinate, tilted, bulk, and total dissipation
functionals along `B.evolvedDensity f₀`.

## Main declarations

- `BoundaryLangevinDiffusion.coordPartial_log_evolvedDensity`: pointwise formulas for
  `∂_i (log f_s)` in terms of `f_s` and `ρ_s`.
- `BoundaryLangevinDiffusion.integral_adjointAt_evolvedRho_eq_zero`: mass conservation
  `∫ (L_s^* ρ_s)(y) dy = 0` for `s > 0`.
- `BoundaryLangevinDiffusion.integral_adjointAt_mul_log_evolvedDensity_eq`: instantaneous
  relative-entropy production formula at every `s > 0`.
- `BoundaryLangevinDiffusion.relativeEntropy_evolvedDensity_balance_Icc`: integrability of total
  dissipation and exact relative-entropy balance on `[ε, t]` (`0 < ε ≤ t`).
- `BoundaryLangevinDiffusion.aestronglyMeasurable_coordFisherInfo_Icc`,
  `BoundaryLangevinDiffusion.aestronglyMeasurable_tiltedCoordFisherInfo_Icc`,
  `BoundaryLangevinDiffusion.aestronglyMeasurable_totalDissipation_Icc`: `AEStronglyMeasurable`
  on `[0, t]` of the Fisher and total dissipation functionals.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Instantaneous Relative-Entropy Production -/

section InstantaneousEntropyProduction

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq ι] in
/-- Every `ℝ`-linear map `V : (ι → ℝ) → (ι → ℝ)` satisfies `(V y i)^2 ≤ C * (1 + dotProduct y y)`
uniformly in `y` and `i`. -/
private lemma linear_coord_sq_le {V : (ι → ℝ) → (ι → ℝ)} (hV : IsLinearMap ℝ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ι → ℝ, ∀ i : ι, (V y i) ^ 2 ≤ C * (1 + dotProduct y y) := by
  classical
  let L := hV.mk' V
  let C : ℝ := ∑ m : ι, ∑ j : ι, (L (Pi.single j (1 : ℝ)) m) ^ 2
  refine ⟨C, Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _, fun y i ↦ ?_⟩
  have hy_decomp : y = ∑ j : ι, y j • (Pi.single j (1 : ℝ) : ι → ℝ) := funext fun m ↦ by
    simp [Finset.sum_apply, Pi.single_apply]
  have hVi : V y i = ∑ j : ι, y j * L (Pi.single j (1 : ℝ)) i := by
    change L y i = _
    conv_lhs => rw [hy_decomp]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun j : ι ↦ y j) (g := fun j : ι ↦ L (Pi.single j (1 : ℝ)) i)
  have hdot : ∑ j : ι, y j ^ 2 = dotProduct y y :=
    Finset.sum_congr rfl fun j _ ↦ sq (y j)
  have hsum_le : ∑ j : ι, (L (Pi.single j (1 : ℝ)) i) ^ 2 ≤ C :=
    Finset.single_le_sum (f := fun m : ι ↦ ∑ j : ι, (L (Pi.single j (1 : ℝ)) m) ^ 2)
      (fun m _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hdot_nn : 0 ≤ dotProduct y y := dotProduct_self_nonneg y
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [hVi]
  calc (∑ j : ι, y j * L (Pi.single j (1 : ℝ)) i) ^ 2
      ≤ (∑ j : ι, y j ^ 2) * ∑ j : ι, (L (Pi.single j (1 : ℝ)) i) ^ 2 := hcs
    _ = dotProduct y y * ∑ j : ι, (L (Pi.single j (1 : ℝ)) i) ^ 2 := by rw [hdot]
    _ ≤ dotProduct y y * C := mul_le_mul_of_nonneg_left hsum_le hdot_nn
    _ ≤ (1 + dotProduct y y) * C := mul_le_mul_of_nonneg_right (by linarith) hC_nn
    _ = C * (1 + dotProduct y y) := mul_comm _ _

omit [Fintype ι] in
/-- Additivity of `coordPartial i` on differentiable functions. -/
private lemma coordPartial_add [Finite ι] (i : ι) {F G : (ι → ℝ) → ℝ} {y : ι → ℝ}
    (hF : DifferentiableAt ℝ F y) (hG : DifferentiableAt ℝ G y) :
    coordPartial i (fun z ↦ F z + G z) y = coordPartial i F y + coordPartial i G y := by
  cases nonempty_fintype ι
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  have hdu := (differentiable_update_coord y i).differentiableAt (x := y i)
  have h1 : DifferentiableAt ℝ (fun r : ℝ ↦ F (Function.update y i r)) (y i) :=
    (by simpa only [Function.update_eq_self] using hF :
      DifferentiableAt ℝ F (Function.update y i (y i))).comp (y i) hdu
  have h2 : DifferentiableAt ℝ (fun r : ℝ ↦ G (Function.update y i r)) (y i) :=
    (by simpa only [Function.update_eq_self] using hG :
      DifferentiableAt ℝ G (Function.update y i (y i))).comp (y i) hdu
  exact deriv_fun_add h1 h2

/-- Rapid-decay integrability of `G * ρ_s` for polynomial-growth continuous `G` (`s > 0`). -/
private lemma integrable_mul_evolvedRho_of_poly
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) {G : (ι → ℝ) → ℝ}
    (hGc : Continuous G) (hGp : HasPolynomialGrowth G) :
    Integrable (fun y ↦ G y * B.evolvedRho f₀ s y) volume :=
  B.integrable_poly_mul_iteratedFDeriv_evolvedRho hA₀ hX hf₀ hs hGp
    (hGc.mul (B.contDiff_evolvedRho hA₀ hX hf₀ hs.le).continuous) 0 fun y ↦ by
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]

/-- Rapid-decay integrability of `G * ∂_i ρ_s` for polynomial-growth continuous `G` (`s > 0`). -/
private lemma integrable_mul_coordPartial_evolvedRho_of_poly
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) (i : ι) {G : (ι → ℝ) → ℝ}
    (hGc : Continuous G) (hGp : HasPolynomialGrowth G) :
    Integrable (fun y ↦ G y * coordPartial i (B.evolvedRho f₀ s) y) volume := by
  have hρ_smooth := B.contDiff_evolvedRho hA₀ hX hf₀ hs.le
  have hρ_diff := hρ_smooth.differentiable (by simp)
  exact B.integrable_poly_mul_iteratedFDeriv_evolvedRho hA₀ hX hf₀ hs hGp
    (hGc.mul (contDiff_coordPartial i hρ_smooth).continuous) 1 fun y ↦ by
      simpa only [Real.norm_eq_abs] using norm_coordPartial_le_iteratedFDeriv_one (hρ_diff y) i

/-- Rapid-decay integrability of `G * ∂_i ∂_j ρ_s` for polynomial-growth continuous `G` (`s > 0`).
-/
private lemma integrable_mul_coordPartial2_evolvedRho_of_poly
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) (i j : ι) {G : (ι → ℝ) → ℝ}
    (hGc : Continuous G) (hGp : HasPolynomialGrowth G) :
    Integrable (fun y ↦ G y * coordPartial i (coordPartial j (B.evolvedRho f₀ s)) y) volume := by
  have hρ_smooth := B.contDiff_evolvedRho hA₀ hX hf₀ hs.le
  have hρ_c2 : ContDiff ℝ 2 (B.evolvedRho f₀ s) := hρ_smooth.of_le (by simp)
  exact B.integrable_poly_mul_iteratedFDeriv_evolvedRho hA₀ hX hf₀ hs hGp
    (hGc.mul (contDiff_coordPartial i (contDiff_coordPartial j hρ_smooth)).continuous) 2 fun y ↦ by
      simpa only [Real.norm_eq_abs] using
        norm_coordPartial_coordPartial_le_iteratedFDeriv_two hρ_c2 j i y

/-- Expansion of `∂_i (X_k ρ_s)` via the product rule. -/
private lemma coordPartial_vecFieldAct_X_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 ≤ s) (k : κ) (i : ι) (y : ι → ℝ) :
    coordPartial i (vecFieldAct (B.X k) (B.evolvedRho f₀ s)) y =
      ∑ j : ι, (coordPartial i (fun z ↦ B.X k z j) y * coordPartial j (B.evolvedRho f₀ s) y +
        B.X k y j * coordPartial i (coordPartial j (B.evolvedRho f₀ s)) y) := by
  have hρ_smooth := B.contDiff_evolvedRho hA₀ hX hf₀ hs
  have hρ_diff := hρ_smooth.differentiable (by simp)
  have h1 : vecFieldAct (B.X k) (B.evolvedRho f₀ s) =
      fun z ↦ ∑ j : ι, B.X k z j * coordPartial j (B.evolvedRho f₀ s) z :=
    funext fun z ↦ vecFieldAct_eq_sum_coordPartial (hρ_diff z)
  have hXj (j : ι) : ContDiff ℝ ∞ (fun z ↦ B.X k z j) :=
    (contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).comp (B.contDiff_X k)
  have hdiff_j (j : ι) :
      DifferentiableAt ℝ (fun z ↦ B.X k z j * coordPartial j (B.evolvedRho f₀ s) z) y :=
    ((hXj j).differentiable (by simp) y).mul
      ((contDiff_coordPartial j hρ_smooth).differentiable (by simp) y)
  have hdiff_s :
      DifferentiableAt ℝ (fun z ↦ ∑ j : ι, B.X k z j * coordPartial j (B.evolvedRho f₀ s) z) y :=
    DifferentiableAt.fun_sum fun j _ ↦ hdiff_j j
  rw [h1, coordPartial_apply, hdiff_s.lineDeriv_eq_fderiv, fderiv_fun_sum fun j _ ↦ hdiff_j j]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← (hdiff_j j).lineDeriv_eq_fderiv, ← coordPartial_apply]
  exact coordPartial_mul i ((hXj j).differentiable (by simp) y)
    ((contDiff_coordPartial j hρ_smooth).differentiable (by simp) y)

/-- Pointwise formulas for `∂_i (log f_s)` at `s > 0` in terms of `f_s` and `ρ_s`. -/
lemma BoundaryLangevinDiffusion.coordPartial_log_evolvedDensity
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) (i : ι) (y : ι → ℝ) :
    coordPartial i (fun z ↦ Real.log (B.evolvedDensity f₀ s z)) y =
        coordPartial i (B.evolvedDensity f₀ s) y / B.evolvedDensity f₀ s y ∧
      coordPartial i (fun z ↦ Real.log (B.evolvedDensity f₀ s z)) y =
        coordPartial i (B.evolvedRho f₀ s) y / B.evolvedRho f₀ s y + y i / (B.TPlus : ℝ) := by
  have hf_diff : Differentiable ℝ (B.evolvedDensity f₀ s) :=
    (B.contDiff_evolvedDensity hA₀ hX hf₀ hs.le).differentiable (by simp)
  have hf_pos : 0 < B.evolvedDensity f₀ s y := B.evolvedDensity_pos hA₀ hX hf₀ hs.le y
  have h1 : coordPartial i (fun z ↦ Real.log (B.evolvedDensity f₀ s z)) y =
      coordPartial i (B.evolvedDensity f₀ s) y / B.evolvedDensity f₀ s y := by
    rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
    have hd : DifferentiableAt ℝ
        (fun r : ℝ ↦ B.evolvedDensity f₀ s (Function.update y i r)) (y i) :=
      (hf_diff.comp (differentiable_update_coord y i)).differentiableAt
    have hlog := hd.hasDerivAt.log (by rw [Function.update_eq_self]; exact hf_pos.ne')
    simpa only [Function.update_eq_self] using hlog.deriv
  refine ⟨h1, ?_⟩
  rw [h1]
  have hf_eq : B.evolvedDensity f₀ s =
      fun z ↦ B.evolvedRho f₀ s z / gaussianRefDensity ι B.TPlus z :=
    funext fun z ↦ B.evolvedDensity_of_pos f₀ hs z
  have hρ_diff : Differentiable ℝ (B.evolvedRho f₀ s) :=
    (B.contDiff_evolvedRho hA₀ hX hf₀ hs.le).differentiable (by simp)
  rw [hf_eq, coordPartial_div_gaussianRefDensity B.TPlus_ne_zero hρ_diff i y]
  have hg_ne : gaussianRefDensity ι B.TPlus y ≠ 0 := (gaussianRefDensity_pos B.TPlus_ne_zero y).ne'
  have hρ_ne : B.evolvedRho f₀ s y ≠ 0 := (B.evolvedRho_pos hA₀ hX hf₀ hs.le y).ne'
  field_simp [hg_ne, hρ_ne]

/-- For `s > 0`, `y ↦ Real.log (B.evolvedDensity f₀ s y)` has polynomial growth and is `C^∞`. -/
private lemma contDiff_and_poly_log_evolvedDensity
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ∞ (fun y ↦ Real.log (B.evolvedDensity f₀ s y)) ∧
      HasPolynomialGrowth (fun y ↦ Real.log (B.evolvedDensity f₀ s y)) := by
  have hc : ContDiff ℝ ∞ (fun y ↦ Real.log (B.evolvedDensity f₀ s y)) :=
    (B.contDiff_evolvedDensity hA₀ hX hf₀ hs.le).log fun y ↦
      (B.evolvedDensity_pos hA₀ hX hf₀ hs.le y).ne'
  obtain ⟨C, _, hC⟩ := B.exists_uniform_abs_log_evolvedDensity_le hA₀ hX hf₀ hs le_rfl
  refine ⟨hc, ?_⟩
  have hdot : HasPolynomialGrowth (fun y : ι → ℝ ↦ C * (1 + dotProduct y y)) := by
    have hd : HasPolynomialGrowth (fun y : ι → ℝ ↦ dotProduct y y) :=
      HasPolynomialGrowth.finsetSum Finset.univ fun i _ ↦ by
        simpa only [sq] using (isAdmissibleObservable_eval i).hasPolynomialGrowth.sq
    exact ((hasPolynomialGrowth_const 1).add hd).const_mul C
  exact hdot.of_le fun y ↦ hC s ⟨le_rfl, le_rfl⟩ y

/-- Volume-integral representation of `dirichletDissipation (B.X k) ν_{T_+} (B.evolvedDensity f₀ s)`
for `s > 0`. -/
private lemma dirichletDissipation_X_evolvedDensity_eq
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) (k : κ) :
    dirichletDissipation (B.X k) (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ s) =
      ∫ y, (vecFieldAct (B.X k) (B.evolvedRho f₀ s) y) ^ 2 / B.evolvedRho f₀ s y := by
  rw [dirichletDissipation_apply, gaussianRefMeasure_eq_withDensity B.TPlus_ne_zero,
    integral_withDensity_eq_integral_toReal_smul
      (contDiff_gaussianRefDensity B.TPlus).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hρ_diff : Differentiable ℝ (B.evolvedRho f₀ s) :=
    (B.contDiff_evolvedRho hA₀ hX hf₀ hs.le).differentiable (by simp)
  have hf_diff : Differentiable ℝ (B.evolvedDensity f₀ s) :=
    (B.contDiff_evolvedDensity hA₀ hX hf₀ hs.le).differentiable (by simp)
  have hf_eq : B.evolvedDensity f₀ s =
      fun z ↦ B.evolvedRho f₀ s z / gaussianRefDensity ι B.TPlus z :=
    funext fun z ↦ B.evolvedDensity_of_pos f₀ hs z
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hvf : vecFieldAct (B.X k) (B.evolvedDensity f₀ s) y =
      vecFieldAct (B.X k) (B.evolvedRho f₀ s) y / gaussianRefDensity ι B.TPlus y := by
    rw [vecFieldAct_eq_sum_coordPartial (hf_diff y), vecFieldAct_eq_sum_coordPartial (hρ_diff y),
      Finset.sum_div]
    have hsplit : ∑ i : ι, B.X k y i * coordPartial i (B.evolvedDensity f₀ s) y =
        ∑ i : ι, (B.X k y i * coordPartial i (B.evolvedRho f₀ s) y /
            gaussianRefDensity ι B.TPlus y +
          ((B.TPlus : ℝ) * gaussianRefDensity ι B.TPlus y)⁻¹ * (y i * B.X k y i) *
            B.evolvedRho f₀ s y) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hf_eq, coordPartial_div_gaussianRefDensity B.TPlus_ne_zero hρ_diff i y]
      have hTp : (B.TPlus : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr B.TPlus_ne_zero
      have hg : gaussianRefDensity ι B.TPlus y ≠ 0 := (gaussianRefDensity_pos B.TPlus_ne_zero y).ne'
      field_simp [hTp, hg]
    rw [hsplit, Finset.sum_add_distrib]
    have hzero : ∑ i : ι, ((B.TPlus : ℝ) * gaussianRefDensity ι B.TPlus y)⁻¹ *
        (y i * B.X k y i) * B.evolvedRho f₀ s y = 0 := by
      have hfac : (∑ i : ι, ((B.TPlus : ℝ) * gaussianRefDensity ι B.TPlus y)⁻¹ *
            (y i * B.X k y i) * B.evolvedRho f₀ s y) =
          (((B.TPlus : ℝ) * gaussianRefDensity ι B.TPlus y)⁻¹ * B.evolvedRho f₀ s y) *
            ∑ i : ι, y i * B.X k y i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfac, B.sum_mul_X_eq_zero k y, mul_zero]
    rw [hzero, add_zero]
  rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussianRefDensity_nonneg B.TPlus y), hvf,
    congrFun hf_eq y]
  have hg : gaussianRefDensity ι B.TPlus y ≠ 0 := (gaussianRefDensity_pos B.TPlus_ne_zero y).ne'
  have hρ : B.evolvedRho f₀ s y ≠ 0 := (B.evolvedRho_pos hA₀ hX hf₀ hs.le y).ne'
  field_simp [hg, hρ]

/-- Unified volume-integral representation of `coordFisherInfo i ν_T (ρ_s / g_T)` for `s > 0` and
`T ≠ 0`. -/
private lemma coordFisherInfo_div_gaussianRefDensity_eq
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) (i : ι) {T : ℝ≥0} (hT : T ≠ 0) :
    coordFisherInfo i (gaussianRefMeasure ι T)
        (fun z ↦ B.evolvedRho f₀ s z / gaussianRefDensity ι T z) =
      ∫ y, (coordPartial i (B.evolvedRho f₀ s) y + (y i / (T : ℝ)) * B.evolvedRho f₀ s y) ^ 2 /
        B.evolvedRho f₀ s y := by
  rw [coordFisherInfo_apply, gaussianRefMeasure_eq_withDensity hT,
    integral_withDensity_eq_integral_toReal_smul
      (contDiff_gaussianRefDensity T).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hρ_diff : Differentiable ℝ (B.evolvedRho f₀ s) :=
    (B.contDiff_evolvedRho hA₀ hX hf₀ hs.le).differentiable (by simp)
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussianRefDensity_nonneg T y),
    coordPartial_div_gaussianRefDensity hT hρ_diff i y]
  have hg : gaussianRefDensity ι T y ≠ 0 := (gaussianRefDensity_pos hT y).ne'
  have hρ : B.evolvedRho f₀ s y ≠ 0 := (B.evolvedRho_pos hA₀ hX hf₀ hs.le y).ne'
  field_simp [hg, hρ]

/-- Volume-integral representation of `coordFisherInfo B.iPlus ν_{T_+} (B.evolvedDensity f₀ s)`. -/
private lemma coordFisherInfo_iPlus_evolvedDensity_eq
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) :
    coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ s) =
      ∫ y, (coordPartial B.iPlus (B.evolvedRho f₀ s) y +
        (y B.iPlus / (B.TPlus : ℝ)) * B.evolvedRho f₀ s y) ^ 2 / B.evolvedRho f₀ s y := by
  have hf_eq : B.evolvedDensity f₀ s =
      fun z ↦ B.evolvedRho f₀ s z / gaussianRefDensity ι B.TPlus z :=
    funext fun z ↦ B.evolvedDensity_of_pos f₀ hs z
  rw [hf_eq]
  exact coordFisherInfo_div_gaussianRefDensity_eq B hA₀ hX hf₀ hs B.iPlus B.TPlus_ne_zero

/-- Volume-integral representation of `tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus f_s`. -/
private lemma tiltedCoordFisherInfo_iMinus_evolvedDensity_eq
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) :
    tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus (B.evolvedDensity f₀ s) =
      ∫ y, (coordPartial B.iMinus (B.evolvedRho f₀ s) y +
        (y B.iMinus / (B.TMinus : ℝ)) * B.evolvedRho f₀ s y) ^ 2 / B.evolvedRho f₀ s y := by
  rw [tiltedCoordFisherInfo_apply]
  have hpt : (fun z ↦ B.evolvedDensity f₀ s z / gaussianRefRatio ι B.TMinus B.TPlus z) =
      fun z ↦ B.evolvedRho f₀ s z / gaussianRefDensity ι B.TMinus z := funext fun z ↦ by
    rw [B.evolvedDensity_of_pos f₀ hs z, gaussianRefRatio_apply]
    have hp : gaussianRefDensity ι B.TPlus z ≠ 0 := (gaussianRefDensity_pos B.TPlus_ne_zero z).ne'
    have hm : gaussianRefDensity ι B.TMinus z ≠ 0 := (gaussianRefDensity_pos B.TMinus_ne_zero z).ne'
    field_simp [hp, hm]
  rw [hpt]
  exact coordFisherInfo_div_gaussianRefDensity_eq B hA₀ hX hf₀ hs B.iMinus B.TMinus_ne_zero

/-- Volume `L¹` integrability of `(∂_i ρ_s + (y_i / T) ρ_s)^2 / ρ_s` for any `i`, `T ≠ 0`, `s > 0`.
-/
private lemma integrable_shifted_sq_coordPartial_evolvedRho_div
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) (i : ι) {T : ℝ≥0} (hT : T ≠ 0) :
    Integrable (fun y ↦
      (coordPartial i (B.evolvedRho f₀ s) y + (y i / (T : ℝ)) * B.evolvedRho f₀ s y) ^ 2 /
        B.evolvedRho f₀ s y) volume := by
  have h := B.integrable_sq_coordPartial_div_gaussianRefDensity hA₀ hX hf₀ hs i hT
  rw [gaussianRefMeasure_eq_withDensity hT,
    integrable_withDensity_iff
      (contDiff_gaussianRefDensity T).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h
  have hρ_diff : Differentiable ℝ (B.evolvedRho f₀ s) :=
    (B.contDiff_evolvedRho hA₀ hX hf₀ hs.le).differentiable (by simp)
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianRefDensity_nonneg T y),
    coordPartial_div_gaussianRefDensity hT hρ_diff i y]
  have hg : gaussianRefDensity ι T y ≠ 0 := (gaussianRefDensity_pos hT y).ne'
  have hρ : B.evolvedRho f₀ s y ≠ 0 := (B.evolvedRho_pos hA₀ hX hf₀ hs.le y).ne'
  field_simp [hg, hρ]

/-- Mass conservation: `∫ (L_s^* ρ_s)(y) dy = 0` for every `s > 0`. -/
theorem BoundaryLangevinDiffusion.integral_adjointAt_evolvedRho_eq_zero
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) :
    ∫ y, B.adjointAt s (B.evolvedRho f₀ s) y = 0 := by
  have h := B.integral_generatorAt_mul_evolvedRho_eq hA₀ hX hf₀ (isAdmissibleObservable_const 1) hs
  have h1 : ∀ V : (ι → ℝ) → (ι → ℝ), vecFieldAct V (fun _ ↦ (1 : ℝ)) = fun _ ↦ 0 :=
    fun _ ↦ funext fun _ ↦ vecFieldAct_const _ _ _
  have h2 : ∀ i : ι, coordPartial i (fun _ ↦ (1 : ℝ)) = fun _ ↦ 0 :=
    fun _ ↦ funext fun _ ↦ coordPartial_const _ _ _
  have hgen : ∀ y : ι → ℝ, B.generatorAt s (fun _ ↦ 1) y = 0 := fun y ↦ by
    simp [BoundaryLangevinDiffusion.generatorAt_apply,
      BoundaryLangevinDiffusion.unscaledGeneratorAt_apply,
      coordOrnsteinUhlenbeck_apply, h1, h2, vecFieldAct_const, coordPartial_const]
  simp only [hgen, zero_mul, integral_zero, one_mul] at h
  exact h.symm

/-- Shared IBP reduction for a single boundary thermostat coordinate `i` at temperature `T`. -/
private lemma integral_bath_mul_log_eq_neg_flux
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) (i : ι) (T : ℝ≥0)
    (hFdL : Integrable (fun y ↦
      ((T : ℝ) * coordPartial i (B.evolvedRho f₀ s) y + y i * B.evolvedRho f₀ s y) *
        coordPartial i (fun z ↦ Real.log (B.evolvedDensity f₀ s z)) y) volume) :
    ∫ y, ((T : ℝ) * coordPartial i (coordPartial i (B.evolvedRho f₀ s)) y +
        coordPartial i (fun z ↦ z i * B.evolvedRho f₀ s z) y) *
        Real.log (B.evolvedDensity f₀ s y) =
      -∫ y, ((T : ℝ) * coordPartial i (B.evolvedRho f₀ s) y + y i * B.evolvedRho f₀ s y) *
        coordPartial i (fun z ↦ Real.log (B.evolvedDensity f₀ s z)) y := by
  let ρ : (ι → ℝ) → ℝ := B.evolvedRho f₀ s
  let L : (ι → ℝ) → ℝ := fun y ↦ Real.log (B.evolvedDensity f₀ s y)
  let F : (ι → ℝ) → ℝ := fun y ↦ (T : ℝ) * coordPartial i ρ y + y i * ρ y
  have hρ_smooth : ContDiff ℝ ∞ ρ := B.contDiff_evolvedRho hA₀ hX hf₀ hs.le
  have hρ_diff : Differentiable ℝ ρ := hρ_smooth.differentiable (by simp)
  obtain ⟨hL_smooth, hL_poly⟩ := contDiff_and_poly_log_evolvedDensity B hA₀ hX hf₀ hs
  have hL_diff : Differentiable ℝ L := hL_smooth.differentiable (by simp)
  have hF_diff : Differentiable ℝ F :=
    ((contDiff_coordPartial i hρ_smooth).differentiable (by simp)).const_mul _ |>.add
      ((differentiable_apply i).mul hρ_diff)
  have hdF : coordPartial i F = fun y ↦
      (T : ℝ) * coordPartial i (coordPartial i ρ) y + coordPartial i (fun z ↦ z i * ρ z) y :=
    funext fun y ↦ by
      have hd1 : DifferentiableAt ℝ (fun z ↦ (T : ℝ) * coordPartial i ρ z) y :=
        (((contDiff_coordPartial i hρ_smooth).differentiable (by simp)) y).const_mul _
      have hd2 : DifferentiableAt ℝ (fun z ↦ z i * ρ z) y :=
        (differentiableAt_apply i y).mul (hρ_diff y)
      have hadd := coordPartial_add i hd1 hd2
      have hcm : coordPartial i (fun z ↦ (T : ℝ) * coordPartial i ρ z) y =
          (T : ℝ) * coordPartial i (coordPartial i ρ) y := by
        rw [coordPartial_mul i (differentiableAt_const _)
          ((contDiff_coordPartial i hρ_smooth).differentiable (by simp) y),
          coordPartial_const, zero_mul, zero_add]
      simpa only [F, hcm] using hadd
  have hFL : Integrable (fun y ↦ F y * L y) volume := by
    have hrew : (fun y ↦ F y * L y) =
        fun y ↦ ((T : ℝ) * L y) * coordPartial i ρ y + (y i * L y) * ρ y :=
      funext fun _ ↦ by dsimp only [F]; ring
    rw [hrew]
    exact (integrable_mul_coordPartial_evolvedRho_of_poly B hA₀ hX hf₀ hs i
      (continuous_const.mul hL_smooth.continuous) (hL_poly.const_mul _)).add
      (integrable_mul_evolvedRho_of_poly B hA₀ hX hf₀ hs
        ((continuous_apply i).mul hL_smooth.continuous)
        ((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul hL_poly))
  have hdFL : Integrable (fun y ↦ coordPartial i F y * L y) volume := by
    have hrew : (fun y ↦ coordPartial i F y * L y) = fun y ↦
        ((T : ℝ) * L y) * coordPartial i (coordPartial i ρ) y +
          (L y * ρ y + (y i * L y) * coordPartial i ρ y) := funext fun y ↦ by
      rw [congrFun hdF y, coordPartial_eval_mul i (hρ_diff y)]; ring
    rw [hrew]
    exact (integrable_mul_coordPartial2_evolvedRho_of_poly B hA₀ hX hf₀ hs i i
      (continuous_const.mul hL_smooth.continuous) (hL_poly.const_mul _)).add
      ((integrable_mul_evolvedRho_of_poly B hA₀ hX hf₀ hs hL_smooth.continuous hL_poly).add
        (integrable_mul_coordPartial_evolvedRho_of_poly B hA₀ hX hf₀ hs i
          ((continuous_apply i).mul hL_smooth.continuous)
          ((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul hL_poly)))
  have hibp := integral_coordPartial_mul_eq_neg i hF_diff hL_diff hFL hdFL hFdL
  rwa [hdF] at hibp

/-- Drift contribution to instantaneous entropy production at `s > 0`. -/
private lemma integral_neg_vecFieldAct_drift_mul_log_eq
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) :
    ∫ y, (-vecFieldAct (B.driftAt s) (B.evolvedRho f₀ s) y) *
        Real.log (B.evolvedDensity f₀ s y) =
      (B.τExt s / (B.TPlus : ℝ)) * ∫ y, y B.iPlus ∂(B.evolvedMeasure f₀ s) := by
  let ρ : (ι → ℝ) → ℝ := B.evolvedRho f₀ s
  let L : (ι → ℝ) → ℝ := fun y ↦ Real.log (B.evolvedDensity f₀ s y)
  have hρ_diff : Differentiable ℝ ρ :=
    (B.contDiff_evolvedRho hA₀ hX hf₀ hs.le).differentiable (by simp)
  obtain ⟨hL_smooth, hL_poly⟩ := contDiff_and_poly_log_evolvedDensity B hA₀ hX hf₀ hs
  have hL_diff : Differentiable ℝ L := hL_smooth.differentiable (by simp)
  have hV_diff : Differentiable ℝ (B.driftAt s) := (B.contDiff_driftAt s).differentiable (by simp)
  have hVi_cont (i : ι) : Continuous (fun y ↦ B.driftAt s y i) :=
    (continuous_apply i).comp (B.contDiff_driftAt s).continuous
  have hVi_poly (i : ι) : HasPolynomialGrowth (fun y ↦ B.driftAt s y i) := by
    have hrew : (fun y ↦ B.driftAt s y i) =
        fun y ↦ B.A₀ y i + B.τExt s * (Pi.single (M := fun _ : ι ↦ ℝ) B.iPlus 1 i) :=
      funext fun y ↦ by
        rw [BoundaryLangevinDiffusion.driftAt_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrew]; exact (B.hasPolynomialGrowth_coord_A₀ i).add (hasPolynomialGrowth_const _)
  have hdVi_const (i : ι) : ∃ c : ℝ, (fun y ↦ coordPartial i (fun z ↦ B.driftAt s z i) y) =
      fun _ ↦ c := by
    let T := hA₀.mk' B.A₀
    refine ⟨T (Pi.single i (1 : ℝ)) i, funext fun y ↦ ?_⟩
    let M := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
      T.toContinuousLinearMap
    have hfun : (fun z ↦ B.driftAt s z i) =
        fun z ↦ M z + B.τExt s * (Pi.single (M := fun _ : ι ↦ ℝ) B.iPlus 1 i) :=
      funext fun z ↦ by
        rw [BoundaryLangevinDiffusion.driftAt_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl
    rw [hfun, coordPartial_apply, (M.differentiableAt.add_const _).lineDeriv_eq_fderiv,
      fderiv_add_const, ContinuousLinearMap.fderiv]; rfl
  have hdVi_cont (i : ι) : Continuous (fun y ↦ coordPartial i (fun z ↦ B.driftAt s z i) y) := by
    obtain ⟨c, hc⟩ := hdVi_const i; rw [hc]; exact continuous_const
  have hdVi_poly (i : ι) :
      HasPolynomialGrowth (fun y ↦ coordPartial i (fun z ↦ B.driftAt s z i) y) := by
    obtain ⟨c, hc⟩ := hdVi_const i; rw [hc]; exact hasPolynomialGrowth_const c
  have hibp : ∫ y, vecFieldAct (B.driftAt s) ρ y * L y =
      -∫ y, ρ y * vecFieldAct (B.driftAt s) L y := by
    refine integral_vecFieldAct_mul_eq_neg hV_diff (B.sum_coordPartial_driftAt_eq_zero s)
      hρ_diff hL_diff (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    · have hrew : (fun y ↦ B.driftAt s y i * ρ y * L y) =
          fun y ↦ (B.driftAt s y i * L y) * ρ y := funext fun _ ↦ by ring
      rw [hrew]
      exact integrable_mul_evolvedRho_of_poly B hA₀ hX hf₀ hs
        ((hVi_cont i).mul hL_smooth.continuous) ((hVi_poly i).mul hL_poly)
    · have hrew : (fun y ↦ coordPartial i (fun z ↦ B.driftAt s z i) y * ρ y * L y) =
          fun y ↦ (coordPartial i (fun z ↦ B.driftAt s z i) y * L y) * ρ y :=
        funext fun _ ↦ by ring
      rw [hrew]
      exact integrable_mul_evolvedRho_of_poly B hA₀ hX hf₀ hs
        ((hdVi_cont i).mul hL_smooth.continuous) ((hdVi_poly i).mul hL_poly)
    · have hrew : (fun y ↦ B.driftAt s y i * coordPartial i ρ y * L y) =
          fun y ↦ (B.driftAt s y i * L y) * coordPartial i ρ y := funext fun _ ↦ by ring
      rw [hrew]
      exact integrable_mul_coordPartial_evolvedRho_of_poly B hA₀ hX hf₀ hs i
        ((hVi_cont i).mul hL_smooth.continuous) ((hVi_poly i).mul hL_poly)
    · have hrew : (fun y ↦ B.driftAt s y i * ρ y * coordPartial i L y) = fun y ↦
          B.driftAt s y i * coordPartial i ρ y +
            (B.driftAt s y i * (y i / (B.TPlus : ℝ))) * ρ y := funext fun y ↦ by
        rw [(B.coordPartial_log_evolvedDensity hA₀ hX hf₀ hs i y).2]
        dsimp only [ρ]
        have hρ_ne : B.evolvedRho f₀ s y ≠ 0 := (B.evolvedRho_pos hA₀ hX hf₀ hs.le y).ne'
        field_simp [hρ_ne]
      rw [hrew]
      refine (integrable_mul_coordPartial_evolvedRho_of_poly B hA₀ hX hf₀ hs i
        (hVi_cont i) (hVi_poly i)).add
        (integrable_mul_evolvedRho_of_poly B hA₀ hX hf₀ hs
          ((hVi_cont i).mul ((continuous_apply i).div_const _)) ?_)
      have hev : HasPolynomialGrowth (fun y : ι → ℝ ↦ y i / (B.TPlus : ℝ)) := by
        simpa only [div_eq_inv_mul] using
          (isAdmissibleObservable_eval i).hasPolynomialGrowth.const_mul (B.TPlus : ℝ)⁻¹
      exact (hVi_poly i).mul hev
  have hvf_zero : ∫ y, vecFieldAct (B.driftAt s) ρ y = 0 := by
    have h := integral_vecFieldAct_mul_eq_neg hV_diff (B.sum_coordPartial_driftAt_eq_zero s)
      hρ_diff (differentiable_const (1 : ℝ))
      (fun i ↦ by
        simpa only [mul_one] using
          integrable_mul_evolvedRho_of_poly B hA₀ hX hf₀ hs (hVi_cont i) (hVi_poly i))
      (fun i ↦ by
        simpa only [mul_one] using
          integrable_mul_evolvedRho_of_poly B hA₀ hX hf₀ hs (hdVi_cont i) (hdVi_poly i))
      (fun i ↦ by
        simpa only [mul_one] using
          integrable_mul_coordPartial_evolvedRho_of_poly B hA₀ hX hf₀ hs i
            (hVi_cont i) (hVi_poly i))
      (fun i ↦ by simp only [coordPartial_const, mul_zero]; exact integrable_zero _ _ _)
    simpa only [mul_one, vecFieldAct_const, mul_zero, integral_zero, neg_zero] using h
  have hpt : (fun y ↦ ρ y * vecFieldAct (B.driftAt s) L y) =
      fun y ↦ vecFieldAct (B.driftAt s) ρ y +
        (B.τExt s / (B.TPlus : ℝ)) * (y B.iPlus * ρ y) := funext fun y ↦ by
    rw [vecFieldAct_eq_sum_coordPartial (hL_diff y), vecFieldAct_eq_sum_coordPartial (hρ_diff y),
      Finset.mul_sum]
    have hterm : ∑ i : ι, ρ y * (B.driftAt s y i * coordPartial i L y) =
        ∑ i : ι, (B.driftAt s y i * coordPartial i ρ y +
          (y i * B.driftAt s y i) * (ρ y / (B.TPlus : ℝ))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(B.coordPartial_log_evolvedDensity hA₀ hX hf₀ hs i y).2]
      dsimp only [ρ]
      have hρ_ne : B.evolvedRho f₀ s y ≠ 0 := (B.evolvedRho_pos hA₀ hX hf₀ hs.le y).ne'
      field_simp [hρ_ne]
    rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hsum_drift : ∑ i : ι, y i * B.driftAt s y i = B.τExt s * y B.iPlus := by
      have hs1 : ∑ i : ι, y i * B.driftAt s y i =
          (∑ i : ι, y i * B.A₀ y i) +
            ∑ i : ι, y i * (B.τExt s * Pi.single (M := fun _ : ι ↦ ℝ) B.iPlus 1 i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [BoundaryLangevinDiffusion.driftAt_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hs1, B.sum_mul_A₀_eq_zero y, zero_add]
      have hs2 : ∑ i : ι, y i * (B.τExt s * Pi.single (M := fun _ : ι ↦ ℝ) B.iPlus 1 i) =
          y B.iPlus * (B.τExt s * 1) := by
        rw [Finset.sum_eq_single B.iPlus]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs2]; ring
    rw [hsum_drift]; ring
  have hint_vf : Integrable (fun y ↦ vecFieldAct (B.driftAt s) ρ y) volume := by
    have hrew : (fun y ↦ vecFieldAct (B.driftAt s) ρ y) =
        fun y ↦ ∑ i : ι, B.driftAt s y i * coordPartial i ρ y :=
      funext fun y ↦ vecFieldAct_eq_sum_coordPartial (hρ_diff y)
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_mul_coordPartial_evolvedRho_of_poly B hA₀ hX hf₀ hs i (hVi_cont i) (hVi_poly i)
  have hint_ev : Integrable (fun y ↦ (B.τExt s / (B.TPlus : ℝ)) * (y B.iPlus * ρ y)) volume :=
    (integrable_mul_evolvedRho_of_poly B hA₀ hX hf₀ hs (continuous_apply B.iPlus)
      (isAdmissibleObservable_eval B.iPlus).hasPolynomialGrowth).const_mul _
  have hneg : (fun y ↦ (-vecFieldAct (B.driftAt s) ρ y) * L y) =
      fun y ↦ -(vecFieldAct (B.driftAt s) ρ y * L y) := funext fun _ ↦ neg_mul _ _
  rw [hneg, integral_neg, hibp, neg_neg, hpt, integral_add hint_vf hint_ev, hvf_zero, zero_add,
    integral_const_mul,
    ← B.integral_evolvedMeasure_eq_integral_mul_evolvedRho hA₀ hX hf₀ (fun y ↦ y B.iPlus) hs.le]

/-- Bulk conservative-noise contribution to instantaneous entropy production at `s > 0`. -/
private lemma integral_vecFieldAct_X_sq_mul_log_eq
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) (k : κ) :
    ∫ y, vecFieldAct (B.X k) (vecFieldAct (B.X k) (B.evolvedRho f₀ s)) y *
        Real.log (B.evolvedDensity f₀ s y) =
      -dirichletDissipation (B.X k) (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ s) := by
  let ρ : (ι → ℝ) → ℝ := B.evolvedRho f₀ s
  let L : (ι → ℝ) → ℝ := fun y ↦ Real.log (B.evolvedDensity f₀ s y)
  have hρ_smooth : ContDiff ℝ ∞ ρ := B.contDiff_evolvedRho hA₀ hX hf₀ hs.le
  have hρ_diff : Differentiable ℝ ρ := hρ_smooth.differentiable (by simp)
  obtain ⟨hL_smooth, hL_poly⟩ := contDiff_and_poly_log_evolvedDensity B hA₀ hX hf₀ hs
  have hL_diff : Differentiable ℝ L := hL_smooth.differentiable (by simp)
  have hXk_diff : Differentiable ℝ (B.X k) := (B.contDiff_X k).differentiable (by simp)
  have hXki_cont (i : ι) : Continuous (fun y ↦ B.X k y i) :=
    (continuous_apply i).comp (B.contDiff_X k).continuous
  have hdXkj_cont (i j : ι) : Continuous (fun y ↦ coordPartial i (fun z ↦ B.X k z j) y) :=
    (contDiff_coordPartial i ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).comp
      (B.contDiff_X k))).continuous
  have hXρ_smooth : ContDiff ℝ ∞ (vecFieldAct (B.X k) ρ) :=
    contDiff_vecFieldAct (B.contDiff_X k) hρ_smooth
  have hInt_Xρ {G : (ι → ℝ) → ℝ} (hGc : Continuous G) (hGp : HasPolynomialGrowth G) :
      Integrable (fun y ↦ G y * vecFieldAct (B.X k) ρ y) volume := by
    have hrew : (fun y ↦ G y * vecFieldAct (B.X k) ρ y) =
        fun y ↦ ∑ j : ι, (G y * B.X k y j) * coordPartial j ρ y := funext fun y ↦ by
      rw [vecFieldAct_eq_sum_coordPartial (hρ_diff y), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      integrable_mul_coordPartial_evolvedRho_of_poly B hA₀ hX hf₀ hs j
        (hGc.mul (hXki_cont j)) (hGp.mul (B.hasPolynomialGrowth_coord_X k j))
  have hInt_dXρ (i : ι) {G : (ι → ℝ) → ℝ} (hGc : Continuous G) (hGp : HasPolynomialGrowth G) :
      Integrable (fun y ↦ G y * coordPartial i (vecFieldAct (B.X k) ρ) y) volume := by
    have hrew : (fun y ↦ G y * coordPartial i (vecFieldAct (B.X k) ρ) y) = fun y ↦
        ∑ j : ι, ((G y * coordPartial i (fun z ↦ B.X k z j) y) * coordPartial j ρ y +
          (G y * B.X k y j) * coordPartial i (coordPartial j ρ) y) := funext fun y ↦ by
      rw [coordPartial_vecFieldAct_X_evolvedRho B hA₀ hX hf₀ hs.le k i y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    refine integrable_finsetSum Finset.univ fun j _ ↦ Integrable.add ?_ ?_
    · exact integrable_mul_coordPartial_evolvedRho_of_poly B hA₀ hX hf₀ hs j
        (hGc.mul (hdXkj_cont i j)) (hGp.mul (B.hasPolynomialGrowth_coordPartial_X k i j))
    · exact integrable_mul_coordPartial2_evolvedRho_of_poly B hA₀ hX hf₀ hs i j
        (hGc.mul (hXki_cont j)) (hGp.mul (B.hasPolynomialGrowth_coord_X k j))
  obtain ⟨CX, _, hCX⟩ := linear_coord_sq_le (hX k)
  have hibp : ∫ y, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y * L y =
      -∫ y, vecFieldAct (B.X k) ρ y * vecFieldAct (B.X k) L y := by
    refine integral_vecFieldAct_mul_eq_neg hXk_diff (B.sum_coordPartial_X_eq_zero k)
      (hXρ_smooth.differentiable (by simp)) hL_diff
      (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    · have hrew : (fun y ↦ B.X k y i * vecFieldAct (B.X k) ρ y * L y) =
          fun y ↦ (B.X k y i * L y) * vecFieldAct (B.X k) ρ y := funext fun _ ↦ by ring
      rw [hrew]
      exact hInt_Xρ ((hXki_cont i).mul hL_smooth.continuous)
        ((B.hasPolynomialGrowth_coord_X k i).mul hL_poly)
    · have hrew : (fun y ↦ coordPartial i (fun z ↦ B.X k z i) y *
            vecFieldAct (B.X k) ρ y * L y) =
          fun y ↦ (coordPartial i (fun z ↦ B.X k z i) y * L y) * vecFieldAct (B.X k) ρ y :=
        funext fun _ ↦ by ring
      rw [hrew]
      exact hInt_Xρ ((hdXkj_cont i i).mul hL_smooth.continuous)
        ((B.hasPolynomialGrowth_coordPartial_X k i i).mul hL_poly)
    · have hrew : (fun y ↦ B.X k y i * coordPartial i (vecFieldAct (B.X k) ρ) y * L y) =
          fun y ↦ (B.X k y i * L y) * coordPartial i (vecFieldAct (B.X k) ρ) y :=
        funext fun _ ↦ by ring
      rw [hrew]
      exact hInt_dXρ i ((hXki_cont i).mul hL_smooth.continuous)
        ((B.hasPolynomialGrowth_coord_X k i).mul hL_poly)
    · have hrew : (fun y ↦ B.X k y i * vecFieldAct (B.X k) ρ y * coordPartial i L y) = fun y ↦
          (B.X k y i * vecFieldAct (B.X k) ρ y * coordPartial i ρ y) / ρ y +
            (B.X k y i * (y i / (B.TPlus : ℝ))) * vecFieldAct (B.X k) ρ y := funext fun y ↦ by
        rw [(B.coordPartial_log_evolvedDensity hA₀ hX hf₀ hs i y).2]; ring
      rw [hrew]
      refine Integrable.add ?_ (hInt_Xρ ?_ ?_)
      · have hdom : Integrable (fun y ↦
            (vecFieldAct (B.X k) ρ y) ^ 2 / ρ y +
              CX * ((1 + dotProduct y y) * ((coordPartial i ρ y) ^ 2 / ρ y))) volume :=
          (B.integrable_sq_vecFieldAct_X_evolvedRho_div hA₀ hX hf₀ hs k).add
            ((B.integrable_one_add_dot_mul_sq_coordPartial_evolvedRho_div hA₀ hX hf₀ hs i).const_mul
              CX)
        have hcont : Continuous (fun y ↦
            (B.X k y i * vecFieldAct (B.X k) ρ y * coordPartial i ρ y) / ρ y) :=
          (((hXki_cont i).mul hXρ_smooth.continuous).mul
            (contDiff_coordPartial i hρ_smooth).continuous).div hρ_smooth.continuous
            fun y ↦ (B.evolvedRho_pos hA₀ hX hf₀ hs.le y).ne'
        refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        have hρ_pos : 0 < ρ y := B.evolvedRho_pos hA₀ hX hf₀ hs.le y
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hρ_pos]
        have hab : |B.X k y i * vecFieldAct (B.X k) ρ y * coordPartial i ρ y| ≤
            (vecFieldAct (B.X k) ρ y) ^ 2 + (B.X k y i) ^ 2 * (coordPartial i ρ y) ^ 2 := by
          have hsq1 := sq_nonneg (|vecFieldAct (B.X k) ρ y| - |B.X k y i * coordPartial i ρ y|)
          have h1 : |B.X k y i * vecFieldAct (B.X k) ρ y * coordPartial i ρ y| =
              |vecFieldAct (B.X k) ρ y| * |B.X k y i * coordPartial i ρ y| := by
            rw [← abs_mul]; congr 1; ring
          have h2 : |B.X k y i * coordPartial i ρ y| ^ 2 =
              (B.X k y i) ^ 2 * (coordPartial i ρ y) ^ 2 := by
            rw [sq_abs, mul_pow]
          nlinarith [sq_abs (vecFieldAct (B.X k) ρ y), sq_nonneg (vecFieldAct (B.X k) ρ y),
            sq_nonneg (B.X k y i * coordPartial i ρ y)]
        have hXbd : (B.X k y i) ^ 2 * (coordPartial i ρ y) ^ 2 ≤
            CX * (1 + dotProduct y y) * (coordPartial i ρ y) ^ 2 :=
          mul_le_mul_of_nonneg_right (hCX y i) (sq_nonneg _)
        calc |B.X k y i * vecFieldAct (B.X k) ρ y * coordPartial i ρ y| / ρ y
            ≤ ((vecFieldAct (B.X k) ρ y) ^ 2 +
                CX * (1 + dotProduct y y) * (coordPartial i ρ y) ^ 2) / ρ y :=
              div_le_div_of_nonneg_right (by linarith) hρ_pos.le
          _ = (vecFieldAct (B.X k) ρ y) ^ 2 / ρ y +
                CX * ((1 + dotProduct y y) * ((coordPartial i ρ y) ^ 2 / ρ y)) := by ring
      · exact (hXki_cont i).mul ((continuous_apply i).div_const _)
      · have hev : HasPolynomialGrowth (fun y : ι → ℝ ↦ y i / (B.TPlus : ℝ)) := by
          simpa only [div_eq_inv_mul] using
            (isAdmissibleObservable_eval i).hasPolynomialGrowth.const_mul (B.TPlus : ℝ)⁻¹
        exact (B.hasPolynomialGrowth_coord_X k i).mul hev
  rw [hibp, dirichletDissipation_X_evolvedDensity_eq B hA₀ hX hf₀ hs k]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hXL : vecFieldAct (B.X k) L y = vecFieldAct (B.X k) ρ y / ρ y := by
    rw [vecFieldAct_eq_sum_coordPartial (hL_diff y), vecFieldAct_eq_sum_coordPartial (hρ_diff y),
      Finset.sum_div]
    have hsplit : ∑ i : ι, B.X k y i * coordPartial i L y =
        ∑ i : ι, (B.X k y i * coordPartial i ρ y / ρ y + (y i * B.X k y i) * (B.TPlus : ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(B.coordPartial_log_evolvedDensity hA₀ hX hf₀ hs i y).2]; ring
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, B.sum_mul_X_eq_zero k y, zero_mul,
      add_zero]
  rw [hXL]; ring

/-- Right-bath contribution to instantaneous entropy production at `s > 0`. -/
private lemma integral_rightBath_mul_log_eq
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) :
    ∫ y, ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (B.evolvedRho f₀ s)) y +
        coordPartial B.iPlus (fun z ↦ z B.iPlus * B.evolvedRho f₀ s z) y) *
        Real.log (B.evolvedDensity f₀ s y) =
      -((B.TPlus : ℝ) *
        coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ s)) := by
  have hFdL_eq : (fun y ↦
      ((B.TPlus : ℝ) * coordPartial B.iPlus (B.evolvedRho f₀ s) y +
          y B.iPlus * B.evolvedRho f₀ s y) *
        coordPartial B.iPlus (fun z ↦ Real.log (B.evolvedDensity f₀ s z)) y) = fun y ↦
      (B.TPlus : ℝ) * ((coordPartial B.iPlus (B.evolvedRho f₀ s) y +
        (y B.iPlus / (B.TPlus : ℝ)) * B.evolvedRho f₀ s y) ^ 2 / B.evolvedRho f₀ s y) :=
    funext fun y ↦ by
      rw [(B.coordPartial_log_evolvedDensity hA₀ hX hf₀ hs B.iPlus y).2]
      have hTp : (B.TPlus : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr B.TPlus_ne_zero
      have hρ_ne : B.evolvedRho f₀ s y ≠ 0 := (B.evolvedRho_pos hA₀ hX hf₀ hs.le y).ne'
      field_simp [hTp, hρ_ne]
  have hFdL : Integrable (fun y ↦
      ((B.TPlus : ℝ) * coordPartial B.iPlus (B.evolvedRho f₀ s) y +
          y B.iPlus * B.evolvedRho f₀ s y) *
        coordPartial B.iPlus (fun z ↦ Real.log (B.evolvedDensity f₀ s z)) y) volume := by
    rw [hFdL_eq]
    exact (integrable_shifted_sq_coordPartial_evolvedRho_div B hA₀ hX hf₀ hs B.iPlus
      B.TPlus_ne_zero).const_mul (B.TPlus : ℝ)
  rw [integral_bath_mul_log_eq_neg_flux B hA₀ hX hf₀ hs B.iPlus B.TPlus hFdL, hFdL_eq,
    integral_const_mul, coordFisherInfo_iPlus_evolvedDensity_eq B hA₀ hX hf₀ hs]

/-- Left-bath contribution to instantaneous entropy production at `s > 0`. -/
private lemma integral_leftBath_mul_log_eq
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) :
    ∫ y, ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus (B.evolvedRho f₀ s)) y +
        coordPartial B.iMinus (fun z ↦ z B.iMinus * B.evolvedRho f₀ s z) y) *
        Real.log (B.evolvedDensity f₀ s y) =
      -((B.TMinus : ℝ) *
          tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus (B.evolvedDensity f₀ s)) +
        ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
          ((B.TMinus : ℝ) - ∫ y, (y B.iMinus) ^ 2 ∂(B.evolvedMeasure f₀ s)) := by
  let cΔ : ℝ := (B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹
  have hρ_diff : Differentiable ℝ (B.evolvedRho f₀ s) :=
    (B.contDiff_evolvedRho hA₀ hX hf₀ hs.le).differentiable (by simp)
  have hFdL_eq : (fun y ↦
      ((B.TMinus : ℝ) * coordPartial B.iMinus (B.evolvedRho f₀ s) y +
          y B.iMinus * B.evolvedRho f₀ s y) *
        coordPartial B.iMinus (fun z ↦ Real.log (B.evolvedDensity f₀ s z)) y) = fun y ↦
      (B.TMinus : ℝ) *
          ((coordPartial B.iMinus (B.evolvedRho f₀ s) y +
            (y B.iMinus / (B.TMinus : ℝ)) * B.evolvedRho f₀ s y) ^ 2 / B.evolvedRho f₀ s y) +
        cΔ * ((B.TMinus : ℝ) * (y B.iMinus * coordPartial B.iMinus (B.evolvedRho f₀ s) y) +
          (y B.iMinus) ^ 2 * B.evolvedRho f₀ s y) := funext fun y ↦ by
    dsimp only [cΔ]
    rw [(B.coordPartial_log_evolvedDensity hA₀ hX hf₀ hs B.iMinus y).2]
    have hTm : (B.TMinus : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr B.TMinus_ne_zero
    have hTp : (B.TPlus : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr B.TPlus_ne_zero
    have hρ_ne : B.evolvedRho f₀ s y ≠ 0 := (B.evolvedRho_pos hA₀ hX hf₀ hs.le y).ne'
    field_simp [hTm, hTp, hρ_ne]; ring
  have hi_fish : Integrable (fun y ↦ (B.TMinus : ℝ) *
      ((coordPartial B.iMinus (B.evolvedRho f₀ s) y +
        (y B.iMinus / (B.TMinus : ℝ)) * B.evolvedRho f₀ s y) ^ 2 / B.evolvedRho f₀ s y)) volume :=
    (integrable_shifted_sq_coordPartial_evolvedRho_div B hA₀ hX hf₀ hs B.iMinus
      B.TMinus_ne_zero).const_mul (B.TMinus : ℝ)
  have hi_ydρ : Integrable (fun y ↦ y B.iMinus * coordPartial B.iMinus (B.evolvedRho f₀ s) y)
      volume :=
    integrable_mul_coordPartial_evolvedRho_of_poly B hA₀ hX hf₀ hs B.iMinus
      (continuous_apply B.iMinus) (isAdmissibleObservable_eval B.iMinus).hasPolynomialGrowth
  have hi_y2ρ : Integrable (fun y ↦ (y B.iMinus) ^ 2 * B.evolvedRho f₀ s y) volume :=
    integrable_mul_evolvedRho_of_poly B hA₀ hX hf₀ hs ((continuous_apply B.iMinus).pow 2)
      (isAdmissibleObservable_eval B.iMinus).hasPolynomialGrowth.sq
  have hi_flux : Integrable (fun y ↦ cΔ *
      ((B.TMinus : ℝ) * (y B.iMinus * coordPartial B.iMinus (B.evolvedRho f₀ s) y) +
        (y B.iMinus) ^ 2 * B.evolvedRho f₀ s y)) volume :=
    ((hi_ydρ.const_mul _).add hi_y2ρ).const_mul cΔ
  have hFdL : Integrable (fun y ↦
      ((B.TMinus : ℝ) * coordPartial B.iMinus (B.evolvedRho f₀ s) y +
          y B.iMinus * B.evolvedRho f₀ s y) *
        coordPartial B.iMinus (fun z ↦ Real.log (B.evolvedDensity f₀ s z)) y) volume := by
    rw [hFdL_eq]; exact hi_fish.add hi_flux
  have h_ibp_y : ∫ y, y B.iMinus * coordPartial B.iMinus (B.evolvedRho f₀ s) y = -1 := by
    have hi_yρ := integrable_mul_evolvedRho_of_poly B hA₀ hX hf₀ hs (continuous_apply B.iMinus)
      (isAdmissibleObservable_eval B.iMinus).hasPolynomialGrowth
    have hc1 (y : ι → ℝ) : coordPartial B.iMinus (fun z : ι → ℝ ↦ z B.iMinus) y = 1 := by
      rw [coordPartial_eq_deriv_update]
      have hu : (fun r : ℝ ↦ Function.update y B.iMinus r B.iMinus) = fun r ↦ r :=
        funext fun r ↦ by simp
      rw [hu, deriv_id'']
    have h1 := integral_coordPartial_mul_eq_neg B.iMinus hρ_diff (differentiable_apply B.iMinus)
      (by simpa only [mul_comm] using hi_yρ)
      (by simpa only [mul_comm] using hi_ydρ)
      (by
        simp only [hc1, mul_one]
        exact (B.integrable_evolvedRho_and_integral_eq_one hA₀ hX hf₀ hs.le).1)
    have hcomm : (fun y ↦ y B.iMinus * coordPartial B.iMinus (B.evolvedRho f₀ s) y) =
        fun y ↦ coordPartial B.iMinus (B.evolvedRho f₀ s) y * y B.iMinus :=
      funext fun _ ↦ mul_comm _ _
    have hones : (fun y ↦ B.evolvedRho f₀ s y *
        coordPartial B.iMinus (fun z : ι → ℝ ↦ z B.iMinus) y) = B.evolvedRho f₀ s :=
      funext fun y ↦ by rw [hc1 y, mul_one]
    rw [hcomm, h1, hones, (B.integrable_evolvedRho_and_integral_eq_one hA₀ hX hf₀ hs.le).2]
  rw [integral_bath_mul_log_eq_neg_flux B hA₀ hX hf₀ hs B.iMinus B.TMinus hFdL, hFdL_eq,
    integral_add hi_fish hi_flux, integral_const_mul, integral_const_mul,
    integral_add (hi_ydρ.const_mul _) hi_y2ρ, integral_const_mul, h_ibp_y,
    ← B.integral_evolvedMeasure_eq_integral_mul_evolvedRho hA₀ hX hf₀ (fun y ↦ (y B.iMinus) ^ 2)
      hs.le,
    ← tiltedCoordFisherInfo_iMinus_evolvedDensity_eq B hA₀ hX hf₀ hs]
  dsimp only [cΔ]; ring

/-- Instantaneous relative-entropy production identity at every positive time `s > 0`. -/
theorem BoundaryLangevinDiffusion.integral_adjointAt_mul_log_evolvedDensity_eq
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {s : ℝ} (hs : 0 < s) :
    ∫ y, B.adjointAt s (B.evolvedRho f₀ s) y * Real.log (B.evolvedDensity f₀ s y) =
      -(B.scale / 2) * B.totalDissipation (B.evolvedDensity f₀ s) +
        B.scale *
          ((B.τExt s / (B.TPlus : ℝ)) * (∫ y, y B.iPlus ∂(B.evolvedMeasure f₀ s)) +
            (B.γTilde / 2) * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
              ((B.TMinus : ℝ) - ∫ y, (y B.iMinus) ^ 2 ∂(B.evolvedMeasure f₀ s))) := by
  let ρ : (ι → ℝ) → ℝ := B.evolvedRho f₀ s
  let L : (ι → ℝ) → ℝ := fun y ↦ Real.log (B.evolvedDensity f₀ s y)
  have hρ_smooth : ContDiff ℝ ∞ ρ := B.contDiff_evolvedRho hA₀ hX hf₀ hs.le
  have hρ_diff : Differentiable ℝ ρ := hρ_smooth.differentiable (by simp)
  obtain ⟨hL_smooth, hL_poly⟩ := contDiff_and_poly_log_evolvedDensity B hA₀ hX hf₀ hs
  have hi_drift : Integrable (fun y ↦ (-vecFieldAct (B.driftAt s) ρ y) * L y) volume := by
    have hrew : (fun y ↦ (-vecFieldAct (B.driftAt s) ρ y) * L y) =
        fun y ↦ ∑ i : ι, (-(B.driftAt s y i * L y)) * coordPartial i ρ y := funext fun y ↦ by
      rw [vecFieldAct_eq_sum_coordPartial (hρ_diff y), ← Finset.sum_neg_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hVi_cont : Continuous (fun y ↦ B.driftAt s y i) :=
      (continuous_apply i).comp (B.contDiff_driftAt s).continuous
    have hVi_poly : HasPolynomialGrowth (fun y ↦ B.driftAt s y i) := by
      have hr : (fun y ↦ B.driftAt s y i) =
          fun y ↦ B.A₀ y i + B.τExt s * (Pi.single (M := fun _ : ι ↦ ℝ) B.iPlus 1 i) :=
        funext fun y ↦ by
          rw [BoundaryLangevinDiffusion.driftAt_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hr]; exact (B.hasPolynomialGrowth_coord_A₀ i).add (hasPolynomialGrowth_const _)
    exact integrable_mul_coordPartial_evolvedRho_of_poly B hA₀ hX hf₀ hs i
      (hVi_cont.mul hL_smooth.continuous).neg (hVi_poly.mul hL_poly).neg
  have hi_bulk (k : κ) :
      Integrable (fun y ↦ vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y * L y) volume := by
    have hXρ_smooth : ContDiff ℝ ∞ (vecFieldAct (B.X k) ρ) :=
      contDiff_vecFieldAct (B.contDiff_X k) hρ_smooth
    have hrew : (fun y ↦ vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y * L y) = fun y ↦
        ∑ i : ι, ∑ j : ι,
          ((B.X k y i * coordPartial i (fun z ↦ B.X k z j) y * L y) * coordPartial j ρ y +
            (B.X k y i * B.X k y j * L y) * coordPartial i (coordPartial j ρ) y) :=
      funext fun y ↦ by
        rw [vecFieldAct_eq_sum_coordPartial (hXρ_smooth.differentiable (by simp) y), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coordPartial_vecFieldAct_X_evolvedRho B hA₀ hX hf₀ hs.le k i y,
          Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    refine integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ Integrable.add ?_ ?_
    · have hXi_c : Continuous (fun y ↦ B.X k y i) :=
        (continuous_apply i).comp (B.contDiff_X k).continuous
      have hdX_c : Continuous (fun y ↦ coordPartial i (fun z ↦ B.X k z j) y) :=
        (contDiff_coordPartial i ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).comp
          (B.contDiff_X k))).continuous
      exact integrable_mul_coordPartial_evolvedRho_of_poly B hA₀ hX hf₀ hs j
        ((hXi_c.mul hdX_c).mul hL_smooth.continuous)
        (((B.hasPolynomialGrowth_coord_X k i).mul
          (B.hasPolynomialGrowth_coordPartial_X k i j)).mul hL_poly)
    · have hXi_c : Continuous (fun y ↦ B.X k y i) :=
        (continuous_apply i).comp (B.contDiff_X k).continuous
      have hXj_c : Continuous (fun y ↦ B.X k y j) :=
        (continuous_apply j).comp (B.contDiff_X k).continuous
      exact integrable_mul_coordPartial2_evolvedRho_of_poly B hA₀ hX hf₀ hs i j
        ((hXi_c.mul hXj_c).mul hL_smooth.continuous)
        (((B.hasPolynomialGrowth_coord_X k i).mul
          (B.hasPolynomialGrowth_coord_X k j)).mul hL_poly)
  have hi_bath (i : ι) (T : ℝ≥0) :
      Integrable (fun y ↦ ((T : ℝ) * coordPartial i (coordPartial i ρ) y +
        coordPartial i (fun z ↦ z i * ρ z) y) * L y) volume := by
    have hrew : (fun y ↦ ((T : ℝ) * coordPartial i (coordPartial i ρ) y +
          coordPartial i (fun z ↦ z i * ρ z) y) * L y) = fun y ↦
        ((T : ℝ) * L y) * coordPartial i (coordPartial i ρ) y +
          (L y * ρ y + (y i * L y) * coordPartial i ρ y) := funext fun y ↦ by
      rw [coordPartial_eval_mul i (hρ_diff y)]; ring
    rw [hrew]
    exact (integrable_mul_coordPartial2_evolvedRho_of_poly B hA₀ hX hf₀ hs i i
      (continuous_const.mul hL_smooth.continuous) (hL_poly.const_mul _)).add
      ((integrable_mul_evolvedRho_of_poly B hA₀ hX hf₀ hs hL_smooth.continuous hL_poly).add
        (integrable_mul_coordPartial_evolvedRho_of_poly B hA₀ hX hf₀ hs i
          ((continuous_apply i).mul hL_smooth.continuous)
          ((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul hL_poly)))
  have hsplit : (fun y ↦ B.adjointAt s ρ y * L y) = fun y ↦
      B.scale * (((-vecFieldAct (B.driftAt s) ρ y) * L y +
        (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y * L y) +
        (B.γTilde / 2) *
          ((((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus ρ) y +
              coordPartial B.iMinus (fun z ↦ z B.iMinus * ρ z) y) * L y) +
            (((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus ρ) y +
              coordPartial B.iPlus (fun z ↦ z B.iPlus * ρ z) y) * L y))) :=
    funext fun y ↦ by
      rw [BoundaryLangevinDiffusion.adjointAt_apply, mul_assoc, add_mul, add_mul,
        mul_assoc (B.γ / 2), Finset.sum_mul]
      ring
  have hi_b_sum : Integrable (fun y ↦
      (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y * L y) volume :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hi_bulk k).const_mul (B.γ / 2)
  have hi_db : Integrable (fun y ↦ (-vecFieldAct (B.driftAt s) ρ y) * L y +
      (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y * L y) volume :=
    hi_drift.add hi_b_sum
  have hi_mp : Integrable (fun y ↦ (B.γTilde / 2) *
      ((((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus ρ) y +
          coordPartial B.iMinus (fun z ↦ z B.iMinus * ρ z) y) * L y) +
        (((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus ρ) y +
          coordPartial B.iPlus (fun z ↦ z B.iPlus * ρ z) y) * L y))) volume :=
    ((hi_bath B.iMinus B.TMinus).add (hi_bath B.iPlus B.TPlus)).const_mul (B.γTilde / 2)
  rw [hsplit, integral_const_mul, integral_add hi_db hi_mp, integral_add hi_drift hi_b_sum,
    integral_const_mul, integral_finsetSum Finset.univ (fun k _ ↦ hi_bulk k), integral_const_mul,
    integral_add (hi_bath B.iMinus B.TMinus) (hi_bath B.iPlus B.TPlus),
    integral_neg_vecFieldAct_drift_mul_log_eq B hA₀ hX hf₀ hs,
    integral_leftBath_mul_log_eq B hA₀ hX hf₀ hs,
    integral_rightBath_mul_log_eq B hA₀ hX hf₀ hs]
  have hsum_k : ∑ k : κ, ∫ y, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) y * L y =
      -∑ k : κ, dirichletDissipation (B.X k) (gaussianRefMeasure ι B.TPlus)
        (B.evolvedDensity f₀ s) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ integral_vecFieldAct_X_sq_mul_log_eq B hA₀ hX hf₀ hs k
  rw [hsum_k, BoundaryLangevinDiffusion.totalDissipation_apply]
  ring

end InstantaneousEntropyProduction

/-! ### Section 2: Positive-Time Entropy Balance and Dissipation Measurability -/

section PositiveTimeEntropyBalanceAndMeasurability

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- `relativeEntropy ν_{T_+} (f_r) = ∫ ρ_r(y) log(f_r(y)) dy` for every `r : ℝ`. -/
lemma BoundaryLangevinDiffusion.relativeEntropy_evolvedDensity_eq_integral_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) (f₀ : (ι → ℝ) → ℝ) (r : ℝ) :
    relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ r) =
      ∫ y, B.evolvedRho f₀ r y * Real.log (B.evolvedDensity f₀ r y) := by
  rw [relativeEntropy_apply, gaussianRefMeasure_eq_withDensity B.TPlus_ne_zero,
    integral_withDensity_eq_integral_toReal_smul
      (contDiff_gaussianRefDensity B.TPlus).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussianRefDensity_nonneg B.TPlus y), ← mul_assoc,
    mul_comm (gaussianRefDensity ι B.TPlus y), B.evolvedDensity_mul_gaussianRefDensity f₀ r y]

/-- Joint `L¹` integrability of `(s, y) ↦ (L_s^* ρ_s)(y) * (log(f_s(y)) + 1)` on
`(volume.restrict (Set.Icc ε t)).prod volume` (`0 < ε ≤ t`). -/
private lemma integrable_adjointAt_mul_log_add_one_prod
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {ε t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) :
    Integrable
      (fun q : ℝ × (ι → ℝ) ↦ B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2 *
        (Real.log (B.evolvedDensity f₀ q.1 q.2) + 1))
      ((volume.restrict (Set.Icc ε t)).prod volume) := by
  obtain ⟨CL, _, hCL⟩ := B.exists_uniform_abs_log_evolvedDensity_le hA₀ hX hf₀ hε hεt
  obtain ⟨M, _, hM⟩ := B.exists_uniform_weighted_abs_adjointAt_evolvedRho_le
    hA₀ hX hf₀ hε hεt (Fintype.card ι + 1)
  have hcont_h : ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦ B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2 *
        (Real.log (B.evolvedDensity f₀ q.1 q.2) + 1))
      (Set.Icc ε t ×ˢ Set.univ) := by
    have hsub : Set.Icc ε t ×ˢ (Set.univ : Set (ι → ℝ)) ⊆ Set.Ioi 0 ×ˢ Set.univ :=
      fun q hq ↦ ⟨lt_of_lt_of_le hε hq.1.1, trivial⟩
    have hc1 := (B.continuousOn_adjointAt_evolvedRho hA₀ hX hf₀).mono hsub
    have hc2 := ((B.continuousOn_evolvedDensity hA₀ hX hf₀).mono hsub).log fun q hq ↦
      (B.evolvedDensity_pos hA₀ hX hf₀ (lt_of_lt_of_le hε hq.1.1).le q.2).ne'
    exact hc1.mul (hc2.add continuousOn_const)
  have hasm : AEStronglyMeasurable
      (fun q : ℝ × (ι → ℝ) ↦ B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2 *
        (Real.log (B.evolvedDensity f₀ q.1 q.2) + 1))
      ((volume.restrict (Set.Icc ε t)).prod volume) := by
    have hres : (volume.restrict (Set.Icc ε t)).prod (volume : Measure (ι → ℝ)) =
        (volume : Measure (ℝ × (ι → ℝ))).restrict (Set.Icc ε t ×ˢ Set.univ) := by
      rw [Measure.volume_eq_prod]
      conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure (ι → ℝ)))]
      rw [Measure.prod_restrict]
    rw [hres]
    exact hcont_h.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hdom : Integrable (fun q : ℝ × (ι → ℝ) ↦
      ((CL + 1) * M) * (1 + dotProduct q.2 q.2)⁻¹ ^ Fintype.card ι)
      ((volume.restrict (Set.Icc ε t)).prod volume) :=
    (integrableOn_const (by simp) : Integrable (fun _ : ℝ ↦ (CL + 1) * M)
      (volume.restrict (Set.Icc ε t))).mul_prod (integrable_inv_one_add_dotProduct_pow (ι := ι))
  refine hdom.mono' hasm ?_
  have hmem : ∀ᵐ q ∂((volume.restrict (Set.Icc ε t)).prod (volume : Measure (ι → ℝ))),
      q.1 ∈ Set.Icc ε t :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hmem] with q hq
  have hy_nn : 0 ≤ dotProduct q.2 q.2 := dotProduct_self_nonneg q.2
  have hpos : 0 < (1 + dotProduct q.2 q.2) ^ Fintype.card ι := by positivity
  have hlog1 : |Real.log (B.evolvedDensity f₀ q.1 q.2) + 1| ≤
      (CL + 1) * (1 + dotProduct q.2 q.2) := by
    have hab := abs_add_le (Real.log (B.evolvedDensity f₀ q.1 q.2)) 1
    rw [abs_one] at hab
    have hl := hCL q.1 hq q.2
    nlinarith
  rw [Real.norm_eq_abs, abs_mul, inv_pow]
  calc |B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2| * |Real.log (B.evolvedDensity f₀ q.1 q.2) + 1|
      ≤ |B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2| * ((CL + 1) * (1 + dotProduct q.2 q.2)) :=
        mul_le_mul_of_nonneg_left hlog1 (abs_nonneg _)
    _ = ((CL + 1) * ((1 + dotProduct q.2 q.2) ^ (Fintype.card ι + 1) *
          |B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2|)) *
        ((1 + dotProduct q.2 q.2) ^ Fintype.card ι)⁻¹ := by
          rw [pow_succ]; field_simp [hpos.ne']
    _ ≤ ((CL + 1) * M) * ((1 + dotProduct q.2 q.2) ^ Fintype.card ι)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hM q.1 hq q.2) (by linarith))
            (inv_nonneg.mpr hpos.le)

/-- Exact relative-entropy dissipation balance and integrability of total dissipation on every
positive-time closed interval `[ε, t]` (`0 < ε ≤ t`). -/
theorem BoundaryLangevinDiffusion.relativeEntropy_evolvedDensity_balance_Icc
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {ε t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) :
    IntegrableOn (fun s ↦ B.totalDissipation (B.evolvedDensity f₀ s)) (Set.Icc ε t) volume ∧
      relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ t) +
        (B.scale / 2) * ∫ s in Set.Icc ε t, B.totalDissipation (B.evolvedDensity f₀ s) =
      relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ ε) +
        B.scale * ∫ s in Set.Icc ε t,
          ((B.τExt s / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂(B.evolvedMeasure f₀ s)) +
            (B.γTilde / 2) * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
              ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂(B.evolvedMeasure f₀ s))) := by
  let h : ℝ × (ι → ℝ) → ℝ := fun q ↦
    B.adjointAt q.1 (B.evolvedRho f₀ q.1) q.2 * (Real.log (B.evolvedDensity f₀ q.1 q.2) + 1)
  have hprod_int : Integrable h ((volume.restrict (Set.Icc ε t)).prod volume) :=
    integrable_adjointAt_mul_log_add_one_prod B hA₀ hX hf₀ hε hεt
  have hftc (y : ι → ℝ) :
      B.evolvedRho f₀ t y * Real.log (B.evolvedDensity f₀ t y) -
        B.evolvedRho f₀ ε y * Real.log (B.evolvedDensity f₀ ε y) =
      ∫ s in Set.Icc ε t, h (s, y) := by
    have hderiv : ∀ r ∈ Set.uIcc ε t,
        HasDerivAt (fun u ↦ B.evolvedRho f₀ u y * Real.log (B.evolvedDensity f₀ u y))
          (h (r, y)) r := by
      intro r hr
      rw [Set.uIcc_of_le hεt] at hr
      have hr_pos : 0 < r := lt_of_lt_of_le hε hr.1
      have hd_ρ := B.hasDerivAt_evolvedRho hA₀ hX hf₀ hr_pos y
      have hg_pos : 0 < gaussianRefDensity ι B.TPlus y := gaussianRefDensity_pos B.TPlus_ne_zero y
      have hd_f : HasDerivAt (fun u ↦ B.evolvedDensity f₀ u y)
          (B.adjointAt r (B.evolvedRho f₀ r) y / gaussianRefDensity ι B.TPlus y) r := by
        refine (hd_ρ.div_const (gaussianRefDensity ι B.TPlus y)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hr_pos] with u hu
        exact B.evolvedDensity_of_pos f₀ hu y
      have hd_log := hd_f.log (B.evolvedDensity_pos hA₀ hX hf₀ hr_pos.le y).ne'
      have hmul := hd_ρ.mul hd_log
      have hEq : B.adjointAt r (B.evolvedRho f₀ r) y * Real.log (B.evolvedDensity f₀ r y) +
          B.evolvedRho f₀ r y *
            (B.adjointAt r (B.evolvedRho f₀ r) y / gaussianRefDensity ι B.TPlus y /
              B.evolvedDensity f₀ r y) = h (r, y) := by
        dsimp only [h]
        rw [B.evolvedDensity_of_pos f₀ hr_pos y]
        have hρ_ne : B.evolvedRho f₀ r y ≠ 0 := (B.evolvedRho_pos hA₀ hX hf₀ hr_pos.le y).ne'
        have hg_ne : gaussianRefDensity ι B.TPlus y ≠ 0 := hg_pos.ne'
        field_simp [hρ_ne, hg_ne]
      exact hEq ▸ hmul
    have hcont_r : ContinuousOn (fun r ↦ h (r, y)) (Set.Icc ε t) := by
      have hsub : Set.Icc ε t ×ˢ (Set.univ : Set (ι → ℝ)) ⊆ Set.Ioi 0 ×ˢ Set.univ :=
        fun q hq ↦ ⟨lt_of_lt_of_le hε hq.1.1, trivial⟩
      have hc1 := (B.continuousOn_adjointAt_evolvedRho hA₀ hX hf₀).mono hsub
      have hc2 := ((B.continuousOn_evolvedDensity hA₀ hX hf₀).mono hsub).log fun q hq ↦
        (B.evolvedDensity_pos hA₀ hX hf₀ (lt_of_lt_of_le hε hq.1.1).le q.2).ne'
      exact (hc1.mul (hc2.add continuousOn_const)).comp
        (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦ ⟨hr, trivial⟩
    have hi_r : IntervalIntegrable (fun r ↦ h (r, y)) volume ε t :=
      hcont_r.intervalIntegrable_of_Icc hεt
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi_r
    rw [intervalIntegral.integral_of_le hεt, ← MeasureTheory.integral_Icc_eq_integral_Ioc] at heq
    exact heq.symm
  have hi_vol (r : ℝ) (hr : 0 ≤ r) :
      Integrable (fun y ↦ B.evolvedRho f₀ r y * Real.log (B.evolvedDensity f₀ r y)) volume := by
    have h1 := B.integrable_evolvedDensity_mul_log hA₀ hX hf₀ hr
    rw [gaussianRefMeasure_eq_withDensity B.TPlus_ne_zero,
      integrable_withDensity_iff
        (contDiff_gaussianRefDensity B.TPlus).continuous.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussianRefDensity_nonneg B.TPlus y),
      ← B.evolvedDensity_mul_gaussianRefDensity f₀ r y]
    ring
  have hdiff : relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ t) -
      relativeEntropy (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ ε) =
      ∫ s in Set.Icc ε t, ∫ y, h (s, y) := by
    rw [B.relativeEntropy_evolvedDensity_eq_integral_evolvedRho f₀ t,
      B.relativeEntropy_evolvedDensity_eq_integral_evolvedRho f₀ ε,
      ← integral_sub (hi_vol t (hε.le.trans hεt)) (hi_vol ε hε.le)]
    have hpt : (fun y ↦ B.evolvedRho f₀ t y * Real.log (B.evolvedDensity f₀ t y) -
          B.evolvedRho f₀ ε y * Real.log (B.evolvedDensity f₀ ε y)) =
        fun y ↦ ∫ s in Set.Icc ε t, h (s, y) := funext hftc
    rw [hpt]
    exact (integral_prod_symm h hprod_int).symm.trans (integral_prod h hprod_int)
  let flux : ℝ → ℝ := fun s ↦
    (B.τExt s / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂(B.evolvedMeasure f₀ s)) +
      (B.γTilde / 2) * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
        ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂(B.evolvedMeasure f₀ s))
  have hflux_cont : ContinuousOn flux (Set.Ici 0) := by
    have hc_ip := B.continuousOn_integral_evolvedMeasure hA₀ hX hf₀
      (continuous_apply B.iPlus) (isAdmissibleObservable_eval B.iPlus).hasPolynomialGrowth
    have hc_im2 := B.continuousOn_integral_evolvedMeasure hA₀ hX hf₀
      ((continuous_apply B.iMinus).pow 2)
      (isAdmissibleObservable_eval B.iMinus).hasPolynomialGrowth.sq
    have hc_τ : ContinuousOn (fun s ↦ B.τExt s / (B.TPlus : ℝ)) (Set.Ici 0) :=
      (B.contDiff_τExt.continuous.div_const _).continuousOn
    exact (hc_τ.mul hc_ip).add (continuousOn_const.mul (continuousOn_const.sub hc_im2))
  have hflux_int : IntegrableOn flux (Set.Icc ε t) volume :=
    (hflux_cont.mono (show Set.Icc ε t ⊆ Set.Ici 0 from
      fun s hs ↦ hε.le.trans hs.1)).integrableOn_Icc
  have hslice_eq (s : ℝ) (hs : 0 < s) :
      ∫ y, h (s, y) =
        -(B.scale / 2) * B.totalDissipation (B.evolvedDensity f₀ s) + B.scale * flux s := by
    have hi_adj : Integrable (fun y ↦ B.adjointAt s (B.evolvedRho f₀ s) y) volume := by
      obtain ⟨M, _, hM⟩ := B.exists_uniform_weighted_abs_adjointAt_evolvedRho_le
        hA₀ hX hf₀ hs le_rfl (Fintype.card ι)
      have hc : Continuous (fun y ↦ B.adjointAt s (B.evolvedRho f₀ s) y) :=
        (B.continuousOn_adjointAt_evolvedRho hA₀ hX hf₀).comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hs, trivial⟩
      refine integrable_of_weighted_bound hc.aestronglyMeasurable (M := M) fun y ↦ ?_
      rw [Real.norm_eq_abs]; exact hM s ⟨le_rfl, le_rfl⟩ y
    have hi_adjL : Integrable
        (fun y ↦ B.adjointAt s (B.evolvedRho f₀ s) y * Real.log (B.evolvedDensity f₀ s y))
        volume := by
      obtain ⟨CL, hCL_nn, hCL⟩ := B.exists_uniform_abs_log_evolvedDensity_le hA₀ hX hf₀ hs le_rfl
      obtain ⟨M, _, hM⟩ := B.exists_uniform_weighted_abs_adjointAt_evolvedRho_le
        hA₀ hX hf₀ hs le_rfl (Fintype.card ι + 1)
      have hc_a : Continuous (fun y ↦ B.adjointAt s (B.evolvedRho f₀ s) y) :=
        (B.continuousOn_adjointAt_evolvedRho hA₀ hX hf₀).comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hs, trivial⟩
      have hc_l : Continuous (fun y ↦ Real.log (B.evolvedDensity f₀ s y)) :=
        (contDiff_and_poly_log_evolvedDensity B hA₀ hX hf₀ hs).1.continuous
      refine integrable_of_weighted_bound (hc_a.mul hc_l).aestronglyMeasurable (M := CL * M)
        fun y ↦ ?_
      have hy_nn : 0 ≤ dotProduct y y := dotProduct_self_nonneg y
      have hpow_nn : 0 ≤ (1 + dotProduct y y) ^ Fintype.card ι := by positivity
      rw [Real.norm_eq_abs, abs_mul]
      calc (1 + dotProduct y y) ^ Fintype.card ι *
              (|B.adjointAt s (B.evolvedRho f₀ s) y| * |Real.log (B.evolvedDensity f₀ s y)|)
          ≤ (1 + dotProduct y y) ^ Fintype.card ι *
              (|B.adjointAt s (B.evolvedRho f₀ s) y| * (CL * (1 + dotProduct y y))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hCL s ⟨le_rfl, le_rfl⟩ y) (abs_nonneg _)) hpow_nn
        _ = CL * ((1 + dotProduct y y) ^ (Fintype.card ι + 1) *
              |B.adjointAt s (B.evolvedRho f₀ s) y|) := by rw [pow_succ]; ring
        _ ≤ CL * M := mul_le_mul_of_nonneg_left (hM s ⟨le_rfl, le_rfl⟩ y) hCL_nn
    have hrew : (fun y ↦ h (s, y)) = fun y ↦
        B.adjointAt s (B.evolvedRho f₀ s) y * Real.log (B.evolvedDensity f₀ s y) +
          B.adjointAt s (B.evolvedRho f₀ s) y := funext fun _ ↦ by dsimp only [h]; ring
    rw [hrew, integral_add hi_adjL hi_adj,
      B.integral_adjointAt_evolvedRho_eq_zero hA₀ hX hf₀ hs, add_zero]
    exact B.integral_adjointAt_mul_log_evolvedDensity_eq hA₀ hX hf₀ hs
  have hint_left : IntegrableOn (fun s ↦ ∫ y, h (s, y)) (Set.Icc ε t) volume :=
    hprod_int.integral_prod_left
  have hdiss_int : IntegrableOn (fun s ↦ B.totalDissipation (B.evolvedDensity f₀ s))
      (Set.Icc ε t) volume := by
    have hscale_ne : B.scale ≠ 0 := B.scale_pos.ne'
    have hcongr : (fun s ↦ (B.scale / 2)⁻¹ * (B.scale * flux s - ∫ y, h (s, y))) =ᵐ[
        volume.restrict (Set.Icc ε t)]
        fun s ↦ B.totalDissipation (B.evolvedDensity f₀ s) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [hslice_eq s (lt_of_lt_of_le hε hs.1)]
      field_simp [hscale_ne]; ring
    exact (((hflux_int.const_mul B.scale).sub hint_left).const_mul (B.scale / 2)⁻¹).congr hcongr
  refine ⟨hdiss_int, ?_⟩
  have hcongr_int : ∫ s in Set.Icc ε t, ∫ y, h (s, y) =
      ∫ s in Set.Icc ε t,
        (-(B.scale / 2) * B.totalDissipation (B.evolvedDensity f₀ s) + B.scale * flux s) :=
    setIntegral_congr_fun measurableSet_Icc fun s hs ↦ hslice_eq s (lt_of_lt_of_le hε hs.1)
  rw [hcongr_int,
    integral_add (hdiss_int.const_mul (-(B.scale / 2))) (hflux_int.const_mul B.scale),
    integral_const_mul, integral_const_mul] at hdiff
  linarith

omit [DecidableEq ι] in
/-- Measurability helper: if `G` is `ContinuousOn (Set.Ioi 0 ×ˢ Set.univ)` and `φ s = ∫ y, G (s, y)`
for all `s > 0`, then `φ` is `AEStronglyMeasurable` on `Set.Icc 0 t`. -/
private lemma aestronglyMeasurable_integral_of_continuousOn_Ioi
    {G : ℝ × (ι → ℝ) → ℝ} (hG : ContinuousOn G (Set.Ioi 0 ×ˢ Set.univ))
    {φ : ℝ → ℝ} (hφ : ∀ s > 0, φ s = ∫ y, G (s, y)) (t : ℝ) :
    AEStronglyMeasurable φ (volume.restrict (Set.Icc 0 t)) := by
  let U : Set (ℝ × (ι → ℝ)) := Set.Ioi 0 ×ˢ Set.univ
  have hmeas : Measurable (fun q : ℝ × (ι → ℝ) ↦ if 0 < q.1 then G q else 0) := by
    have hU_open : IsOpen U := isOpen_Ioi.prod isOpen_univ
    refine measurable_of_isOpen fun W hW ↦ ?_
    by_cases h0 : (0 : ℝ) ∈ W
    · have hpre : (fun q : ℝ × (ι → ℝ) ↦ if 0 < q.1 then G q else 0) ⁻¹' W =
          (U ∩ G ⁻¹' W) ∪ Uᶜ := by
        ext q
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, U,
          Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true]
        split_ifs with hq
        · simp [hq]
        · simp [hq, h0]
      rw [hpre]
      exact (hG.isOpen_inter_preimage hU_open hW).measurableSet.union hU_open.measurableSet.compl
    · have hpre : (fun q : ℝ × (ι → ℝ) ↦ if 0 < q.1 then G q else 0) ⁻¹' W = U ∩ G ⁻¹' W := by
        ext q
        simp only [Set.mem_preimage, Set.mem_inter_iff, U, Set.mem_prod, Set.mem_Ioi,
          Set.mem_univ, and_true]
        split_ifs with hq
        · simp [hq]
        · simp [hq, h0]
      rw [hpre]
      exact (hG.isOpen_inter_preimage hU_open hW).measurableSet
  have hsm : StronglyMeasurable (fun s : ℝ ↦ ∫ y, (if 0 < s then G (s, y) else 0)) :=
    hmeas.stronglyMeasurable.integral_prod_right'
  refine hsm.aestronglyMeasurable.congr ?_
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp [hs.1, hφ s hs.1]

/-- `AEStronglyMeasurable` on `[0, t]` of `s ↦ coordFisherInfo B.iPlus ν_{T_+} (f_s)`. -/
theorem BoundaryLangevinDiffusion.aestronglyMeasurable_coordFisherInfo_Icc
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀) (t : ℝ) :
    AEStronglyMeasurable
      (fun s ↦ coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ s))
      (volume.restrict (Set.Icc 0 t)) := by
  have hc_ρ := B.continuousOn_evolvedRho hA₀ hX hf₀
  have hc_dρ := B.continuousOn_coordPartial_evolvedRho hA₀ hX hf₀ B.iPlus
  have hc_G : ContinuousOn (fun q : ℝ × (ι → ℝ) ↦
      (coordPartial B.iPlus (B.evolvedRho f₀ q.1) q.2 +
        (q.2 B.iPlus / (B.TPlus : ℝ)) * B.evolvedRho f₀ q.1 q.2) ^ 2 /
        B.evolvedRho f₀ q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) :=
    ((hc_dρ.add ((((continuous_apply B.iPlus).comp continuous_snd).div_const _).continuousOn.mul
      hc_ρ)).pow 2).div hc_ρ fun q hq ↦ (B.evolvedRho_pos hA₀ hX hf₀ hq.1.le q.2).ne'
  exact aestronglyMeasurable_integral_of_continuousOn_Ioi hc_G
    (fun s hs ↦ coordFisherInfo_iPlus_evolvedDensity_eq B hA₀ hX hf₀ hs) t

/-- `AEStronglyMeasurable` on `[0, t]` of `s ↦ tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus f_s`.
-/
theorem BoundaryLangevinDiffusion.aestronglyMeasurable_tiltedCoordFisherInfo_Icc
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀) (t : ℝ) :
    AEStronglyMeasurable
      (fun s ↦ tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus (B.evolvedDensity f₀ s))
      (volume.restrict (Set.Icc 0 t)) := by
  have hc_ρ := B.continuousOn_evolvedRho hA₀ hX hf₀
  have hc_dρ := B.continuousOn_coordPartial_evolvedRho hA₀ hX hf₀ B.iMinus
  have hc_G : ContinuousOn (fun q : ℝ × (ι → ℝ) ↦
      (coordPartial B.iMinus (B.evolvedRho f₀ q.1) q.2 +
        (q.2 B.iMinus / (B.TMinus : ℝ)) * B.evolvedRho f₀ q.1 q.2) ^ 2 /
        B.evolvedRho f₀ q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) :=
    ((hc_dρ.add ((((continuous_apply B.iMinus).comp continuous_snd).div_const _).continuousOn.mul
      hc_ρ)).pow 2).div hc_ρ fun q hq ↦ (B.evolvedRho_pos hA₀ hX hf₀ hq.1.le q.2).ne'
  exact aestronglyMeasurable_integral_of_continuousOn_Ioi hc_G
    (fun s hs ↦ tiltedCoordFisherInfo_iMinus_evolvedDensity_eq B hA₀ hX hf₀ hs) t

/-- `AEStronglyMeasurable` on `[0, t]` of `s ↦ B.totalDissipation (B.evolvedDensity f₀ s)`. -/
theorem BoundaryLangevinDiffusion.aestronglyMeasurable_totalDissipation_Icc
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀) (t : ℝ) :
    AEStronglyMeasurable
      (fun s ↦ B.totalDissipation (B.evolvedDensity f₀ s))
      (volume.restrict (Set.Icc 0 t)) := by
  have hbulk (k : κ) : AEStronglyMeasurable
      (fun s ↦ dirichletDissipation (B.X k) (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ s))
      (volume.restrict (Set.Icc 0 t)) := by
    have hc_ρ := B.continuousOn_evolvedRho hA₀ hX hf₀
    have hc_vf : ContinuousOn (fun q : ℝ × (ι → ℝ) ↦
        vecFieldAct (B.X k) (B.evolvedRho f₀ q.1) q.2) (Set.Ioi 0 ×ˢ Set.univ) := by
      have hc_sum : ContinuousOn (fun q : ℝ × (ι → ℝ) ↦
          ∑ i : ι, B.X k q.2 i * coordPartial i (B.evolvedRho f₀ q.1) q.2)
          (Set.Ioi 0 ×ˢ Set.univ) :=
        continuousOn_finsetSum Finset.univ fun i _ ↦
          (((continuous_apply i).comp (B.contDiff_X k).continuous).comp continuous_snd).continuousOn
            |>.mul (B.continuousOn_coordPartial_evolvedRho hA₀ hX hf₀ i)
      refine hc_sum.congr fun q hq ↦ ?_
      exact vecFieldAct_eq_sum_coordPartial
        (((B.contDiff_evolvedRho hA₀ hX hf₀ hq.1.le).differentiable (by simp)) q.2)
    have hc_G : ContinuousOn (fun q : ℝ × (ι → ℝ) ↦
        (vecFieldAct (B.X k) (B.evolvedRho f₀ q.1) q.2) ^ 2 / B.evolvedRho f₀ q.1 q.2)
        (Set.Ioi 0 ×ˢ Set.univ) :=
      (hc_vf.pow 2).div hc_ρ fun q hq ↦ (B.evolvedRho_pos hA₀ hX hf₀ hq.1.le q.2).ne'
    exact aestronglyMeasurable_integral_of_continuousOn_Ioi hc_G
      (fun s hs ↦ dirichletDissipation_X_evolvedDensity_eq B hA₀ hX hf₀ hs k) t
  have hrew : (fun s ↦ B.totalDissipation (B.evolvedDensity f₀ s)) = fun s ↦
      B.γ * (∑ k : κ,
          dirichletDissipation (B.X k) (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ s)) +
        B.γTilde * (B.TMinus : ℝ) *
          tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus (B.evolvedDensity f₀ s) +
        B.γTilde * (B.TPlus : ℝ) *
          coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) (B.evolvedDensity f₀ s) :=
    funext fun s ↦ B.totalDissipation_apply _
  rw [hrew]
  exact (((Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ hbulk k).const_mul B.γ).add
    ((B.aestronglyMeasurable_tiltedCoordFisherInfo_Icc hA₀ hX hf₀ t).const_mul _)).add
    ((B.aestronglyMeasurable_coordFisherInfo_Icc hA₀ hX hf₀ t).const_mul _)

end PositiveTimeEntropyBalanceAndMeasurability

end ProbabilityTheory
