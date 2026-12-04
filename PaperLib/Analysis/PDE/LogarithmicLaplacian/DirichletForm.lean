module

public import PaperLib.Analysis.PDE.LogarithmicLaplacian.DirichletCompactness
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Full Logarithmic Laplacian Bilinear Form, Sign Decomposition, and Orlicz Modular Bound

Building on `PaperLib.Analysis.PDE.LogarithmicLaplacian.DirichletCompactness`, this module
constructs the full symmetric bilinear form $\mathcal{E}_L$ associated with the logarithmic
Laplacian $L_\Delta$ on `PaperLib.PDE.LogDirichletSpace E Ω hΩ` ($\mathbb{H}(\Omega)$), proves its
Fréchet differentiability, $C^\infty$ smoothness, coercivity modulo $L^2(E)$, and $(S)$-property,
proves the exact positive/negative nonlocal interaction identities and $\ell^2$-geodesic
convexity, and proves the optimal $L^2 \log L$ Orlicz modular bound and small-support $L^2$
concentration estimate.

## Main declarations

* `PaperLib.PDE.LogDirichletSpace.farBilinearForm`,
  `PaperLib.PDE.LogDirichletSpace.logDirichletForm`,
  `PaperLib.PDE.LogDirichletSpace.logDirichletFormCLM`,
  `PaperLib.PDE.LogDirichletSpace.contDiff_logDirichletForm_self`,
  `PaperLib.PDE.LogDirichletSpace.exists_norm_sq_le_logDirichletForm_add`,
  `PaperLib.PDE.LogDirichletSpace.tendsto_of_weak_and_logDirichletForm_sub`.
* `PaperLib.PDE.LogDirichletSpace.posNegInteraction`,
  `PaperLib.PDE.LogDirichletSpace.posNegInteraction_pos`,
  `PaperLib.PDE.LogDirichletSpace.logDirichletForm_posPart_negPart`,
  `PaperLib.PDE.LogDirichletSpace.logDirichletForm_self_eq_pos_add_neg`,
  `PaperLib.PDE.LogDirichletSpace.logDirichletForm_absPart_eq`,
  `PaperLib.PDE.LogDirichletSpace.logDirichletForm_geodesicComb_le`.
* `PaperLib.PDE.LogDirichletSpace.exists_integral_sq_mul_log_le`,
  `PaperLib.PDE.LogDirichletSpace.exists_norm_toLp_sq_le_of_support`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise Real

namespace LogDirichletSpace

/-! ### 1. Full Logarithmic Laplacian Bilinear Form $\mathcal{E}_L$ and Sign Identities -/

section BilinearForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

omit [MeasurableSpace E] [BorelSpace E] in
private lemma finrank_pos [Nontrivial E] : 1 ≤ Module.finrank ℝ E :=
  Nat.succ_le_of_lt Module.finrank_pos

/-- Integrability of $u(x) v(y) j(x - y)$ on $E \times E$ for $u, v \in \mathbb{H}(\Omega)$. -/
theorem integrable_farField_mul (u v : LogDirichletSpace E Ω hΩ) :
    Integrable (fun p : E × E ↦ u p.1 * v p.2 * logFarKernel E (p.1 - p.2)) volume := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : E)
  let X := closedBall (0 : E) R
  have hX_fin : volume X < ⊤ := measure_closedBall_lt_top
  have h1X : MemLp (X.indicator fun _ : E ↦ (1 : ℝ)) 2 volume :=
    memLp_indicator_const 2 isClosed_closedBall.measurableSet.nullMeasurableSet 1
      (Or.inr hX_fin.ne)
  have hu1 : Integrable (u : E → ℝ) volume := by
    refine (h1X.integrable_mul (Lp.memLp u.toLp)).congr ?_
    filter_upwards [u.ae_zero_outside] with x hx
    by_cases hm : x ∈ X
    · rw [Pi.mul_apply, indicator_of_mem hm, one_mul]
    · rw [Pi.mul_apply, indicator_of_notMem hm, zero_mul, ← coe_apply, hx fun h ↦ hm (hR h)]
  have hv1 : Integrable (v : E → ℝ) volume := by
    refine (h1X.integrable_mul (Lp.memLp v.toLp)).congr ?_
    filter_upwards [v.ae_zero_outside] with x hx
    by_cases hm : x ∈ X
    · rw [Pi.mul_apply, indicator_of_mem hm, one_mul]
    · rw [Pi.mul_apply, indicator_of_notMem hm, zero_mul, ← coe_apply, hx fun h ↦ hm (hR h)]
  have hprod : Integrable (fun p : E × E ↦ |u p.1| * |v p.2|) volume := by
    rw [Measure.volume_eq_prod E E]
    exact hu1.abs.mul_prod hv1.abs
  have hmeas : AEStronglyMeasurable
      (fun p : E × E ↦ u p.1 * v p.2 * logFarKernel E (p.1 - p.2)) volume := by
    rw [Measure.volume_eq_prod E E]
    have h1 := (aemeasurable_coe u).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    have h2 := (aemeasurable_coe v).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    exact ((h1.mul h2).mul
      (measurable_logFarKernel.aemeasurable.comp_measurable measurable_sub)).aestronglyMeasurable
  refine hprod.mono' hmeas (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (logFarKernel_nonneg _)]
  exact mul_le_of_le_one_right (by positivity) (logFarKernel_le_one _)

/-- Far-field bilinear form
$\mathcal{E}_{\mathrm{far}}(u, v) = c_d \iint_{E \times E} u(x) v(y) j(x - y)\,dx\,dy$. -/
@[expose] def farBilinearForm (u v : LogDirichletSpace E Ω hΩ) : ℝ :=
  logLaplacianConst (Module.finrank ℝ E) *
    ∫ p : E × E, u p.1 * v p.2 * logFarKernel E (p.1 - p.2)

theorem farBilinearForm_def (u v : LogDirichletSpace E Ω hΩ) :
    farBilinearForm u v =
      logLaplacianConst (Module.finrank ℝ E) *
        ∫ p : E × E, u p.1 * v p.2 * logFarKernel E (p.1 - p.2) := rfl

theorem farBilinearForm_symm (u v : LogDirichletSpace E Ω hΩ) :
    farBilinearForm u v = farBilinearForm v u := by
  rw [farBilinearForm_def, farBilinearForm_def]
  congr 1
  have hint_uv : Integrable (fun p : E × E ↦ u p.1 * v p.2 * logFarKernel E (p.1 - p.2))
      ((volume : Measure E).prod (volume : Measure E)) := by
    simpa [Measure.volume_eq_prod E E] using integrable_farField_mul u v
  have hint_vu : Integrable (fun p : E × E ↦ v p.1 * u p.2 * logFarKernel E (p.1 - p.2))
      ((volume : Measure E).prod (volume : Measure E)) := by
    simpa [Measure.volume_eq_prod E E] using integrable_farField_mul v u
  rw [Measure.volume_eq_prod E E, integral_prod_symm _ hint_uv, integral_prod _ hint_vu]
  refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
  dsimp; rw [← logFarKernel_neg (y - x), neg_sub]; ring

/-- Bound $|\mathcal{E}_{\mathrm{far}}(u, v)| \le c_d |\Omega| \|u\|_{L^2} \|v\|_{L^2}$ when `Ω`
is measurable. -/
theorem abs_farBilinearForm_le_volume [Nontrivial E] (hmΩ : MeasurableSet Ω)
    (u v : LogDirichletSpace E Ω hΩ) :
    |farBilinearForm u v| ≤
      logLaplacianConst (Module.finrank ℝ E) * volume.real Ω * ‖u.toLp‖ * ‖v.toLp‖ := by
  have hcd : 0 < logLaplacianConst (Module.finrank ℝ E) := logLaplacianConst_pos finrank_pos
  have hΩ_lt : volume Ω < ⊤ := hΩ.measure_lt_top
  have h1Ω : MemLp (Ω.indicator fun _ : E ↦ (1 : ℝ)) 2 volume :=
    memLp_indicator_const 2 hmΩ.nullMeasurableSet 1 (Or.inr hΩ_lt.ne)
  have hL1_le : ∀ w : LogDirichletSpace E Ω hΩ,
      (∫ x : E, |w x|) ≤ Real.sqrt (volume.real Ω) * ‖w.toLp‖ := fun w ↦ by
    have heq : (∫ x : E, |w x|) = ⟪h1Ω.toLp _, (Lp.memLp w.toLp).abs.toLp _⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [h1Ω.coeFn_toLp, (Lp.memLp w.toLp).abs.coeFn_toLp, w.ae_zero_outside]
        with x h1 h2 hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2]
      by_cases hm : x ∈ Ω <;> simp [hm, coe_apply, hx]
    have hn1 : ‖h1Ω.toLp _‖ ≤ Real.sqrt (volume.real Ω) := by
      have hsq : ‖h1Ω.toLp _‖ ^ 2 ≤ Real.sqrt (volume.real Ω) ^ 2 := by
        rw [Real.sq_sqrt measureReal_nonneg, ← real_inner_self_eq_norm_sq, L2.inner_def]
        have hc : (∫ x : E, ⟪(h1Ω.toLp _ : E → ℝ) x, (h1Ω.toLp _ : E → ℝ) x⟫_ℝ) =
            ∫ _ in Ω, (1 : ℝ) := by
          rw [← integral_indicator hmΩ]; refine integral_congr_ae ?_
          filter_upwards [h1Ω.coeFn_toLp] with x hx
          simp only [RCLike.inner_apply, conj_trivial]
          by_cases hm : x ∈ Ω <;> simp [hx, hm]
        rw [hc, setIntegral_const, smul_eq_mul, mul_one]
      exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    have hn2 : ‖(Lp.memLp w.toLp).abs.toLp _‖ = ‖w.toLp‖ := by
      have hsq : ‖(Lp.memLp w.toLp).abs.toLp _‖ ^ 2 = ‖w.toLp‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(Lp.memLp w.toLp).abs.coeFn_toLp] with x hx
        simp only [RCLike.inner_apply, conj_trivial]; rw [hx]
        simp only [Pi.abs_apply, ← sq, sq_abs]
      nlinarith [norm_nonneg ((Lp.memLp w.toLp).abs.toLp _), norm_nonneg w.toLp]
    rw [heq]; exact (real_inner_le_norm _ _).trans (hn2 ▸ mul_le_mul_of_nonneg_right hn1
      (norm_nonneg _))
  have hint_u : Integrable (fun x : E ↦ |u x|) volume := by
    refine (h1Ω.integrable_mul (Lp.memLp u.toLp).abs).congr ?_
    filter_upwards [u.ae_zero_outside] with x hx
    by_cases hm : x ∈ Ω <;> simp [hm, coe_apply, hx]
  have hint_v : Integrable (fun x : E ↦ |v x|) volume := by
    refine (h1Ω.integrable_mul (Lp.memLp v.toLp).abs).congr ?_
    filter_upwards [v.ae_zero_outside] with x hx
    by_cases hm : x ∈ Ω <;> simp [hm, coe_apply, hx]
  rw [farBilinearForm_def, abs_mul, abs_of_pos hcd]
  calc logLaplacianConst (Module.finrank ℝ E) *
        |∫ p : E × E, u p.1 * v p.2 * logFarKernel E (p.1 - p.2)|
      ≤ logLaplacianConst (Module.finrank ℝ E) *
          ∫ p : E × E, |u p.1 * v p.2 * logFarKernel E (p.1 - p.2)| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hcd.le
    _ ≤ logLaplacianConst (Module.finrank ℝ E) * ∫ p : E × E, |u p.1| * |v p.2| := by
        refine mul_le_mul_of_nonneg_left ?_ hcd.le
        have hp_prod : Integrable (fun p : E × E ↦ |u p.1| * |v p.2|) volume := by
          rw [Measure.volume_eq_prod E E]; exact hint_u.mul_prod hint_v
        refine integral_mono_ae (integrable_farField_mul u v).abs hp_prod (.of_forall fun p ↦ ?_)
        dsimp
        rw [abs_mul, abs_mul, abs_of_nonneg (logFarKernel_nonneg _)]
        exact mul_le_of_le_one_right (by positivity) (logFarKernel_le_one _)
    _ = logLaplacianConst (Module.finrank ℝ E) * ((∫ x : E, |u x|) * ∫ y : E, |v y|) := by
        rw [Measure.volume_eq_prod E E,
          integral_prod_mul (fun x : E ↦ |u x|) (fun y : E ↦ |v y|)]
    _ ≤ logLaplacianConst (Module.finrank ℝ E) *
          ((Real.sqrt (volume.real Ω) * ‖u.toLp‖) * (Real.sqrt (volume.real Ω) * ‖v.toLp‖)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hL1_le u) (hL1_le v)
          (integral_nonneg fun _ ↦ abs_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) hcd.le
    _ = logLaplacianConst (Module.finrank ℝ E) * volume.real Ω * ‖u.toLp‖ * ‖v.toLp‖ := by
        rw [show (Real.sqrt (volume.real Ω) * ‖u.toLp‖) *
              (Real.sqrt (volume.real Ω) * ‖v.toLp‖) =
            Real.sqrt (volume.real Ω) ^ 2 * ‖u.toLp‖ * ‖v.toLp‖ by ring,
          Real.sq_sqrt measureReal_nonneg]
        ring

/-- Full symmetric bilinear form associated with the logarithmic Laplacian $L_\Delta$:
$$\mathcal{E}_L(u, v) = \mathcal{E}(u, v) - c_d \iint_{E \times E} u(x) v(y) j(x - y)\,dx\,dy
  + \rho_d \int_E u(x) v(x)\,dx.$$ -/
@[expose] def logDirichletForm (u v : LogDirichletSpace E Ω hΩ) : ℝ :=
  nearBilinearForm u v - farBilinearForm u v +
    logLaplacianShift (Module.finrank ℝ E) * ⟪u.toLp, v.toLp⟫_ℝ

theorem logDirichletForm_def (u v : LogDirichletSpace E Ω hΩ) :
    logDirichletForm u v = nearBilinearForm u v - farBilinearForm u v +
      logLaplacianShift (Module.finrank ℝ E) * ⟪u.toLp, v.toLp⟫_ℝ := rfl

theorem logDirichletForm_symm (u v : LogDirichletSpace E Ω hΩ) :
    logDirichletForm u v = logDirichletForm v u := by
  rw [logDirichletForm_def, logDirichletForm_def, nearBilinearForm_symm, farBilinearForm_symm,
    real_inner_comm]

theorem farBilinearForm_add_left (u₁ u₂ v : LogDirichletSpace E Ω hΩ) :
    farBilinearForm (u₁ + u₂) v = farBilinearForm u₁ v + farBilinearForm u₂ v := by
  rw [farBilinearForm_def, farBilinearForm_def, farBilinearForm_def, ← mul_add,
    ← integral_add (integrable_farField_mul u₁ v) (integrable_farField_mul u₂ v)]
  congr 1; refine integral_congr_ae ?_
  have h1 : (fun p : E × E ↦ (u₁ + u₂) p.1) =ᵐ[volume] fun p : E × E ↦ u₁ p.1 + u₂ p.1 := by
    rw [Measure.volume_eq_prod E E]
    exact QuasiMeasurePreserving.ae_eq_comp
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
      (Lp.coeFn_add u₁.toLp u₂.toLp)
  filter_upwards [h1] with p hp; dsimp at hp ⊢; rw [hp]; ring

theorem farBilinearForm_smul_left (c : ℝ) (u v : LogDirichletSpace E Ω hΩ) :
    farBilinearForm (c • u) v = c * farBilinearForm u v := by
  rw [farBilinearForm_def, farBilinearForm_def]
  have hc : (∫ p : E × E, (c • u) p.1 * v p.2 * logFarKernel E (p.1 - p.2)) =
      c * ∫ p : E × E, u p.1 * v p.2 * logFarKernel E (p.1 - p.2) := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    have h1 : (fun p : E × E ↦ (c • u) p.1) =ᵐ[volume] fun p : E × E ↦ c * u p.1 := by
      rw [Measure.volume_eq_prod E E]
      exact QuasiMeasurePreserving.ae_eq_comp
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
          (ν := (volume : Measure E)))
        (Lp.coeFn_smul c u.toLp)
    filter_upwards [h1] with p hp; dsimp at hp ⊢; rw [hp]; ring
  rw [hc]; ring

theorem logDirichletForm_add_left [Nontrivial E] (u₁ u₂ v : LogDirichletSpace E Ω hΩ) :
    logDirichletForm (u₁ + u₂) v = logDirichletForm u₁ v + logDirichletForm u₂ v := by
  simp only [logDirichletForm_def, ← inner_eq, inner_add_left, farBilinearForm_add_left, toLp_add]
  ring

theorem logDirichletForm_add_right [Nontrivial E] (u v₁ v₂ : LogDirichletSpace E Ω hΩ) :
    logDirichletForm u (v₁ + v₂) = logDirichletForm u v₁ + logDirichletForm u v₂ := by
  rw [logDirichletForm_symm, logDirichletForm_add_left, logDirichletForm_symm v₁ u,
    logDirichletForm_symm v₂ u]

theorem logDirichletForm_smul_left [Nontrivial E] (c : ℝ) (u v : LogDirichletSpace E Ω hΩ) :
    logDirichletForm (c • u) v = c * logDirichletForm u v := by
  simp only [logDirichletForm_def, ← inner_eq, real_inner_smul_left, farBilinearForm_smul_left,
    toLp_smul]; ring

theorem logDirichletForm_smul_right [Nontrivial E] (c : ℝ) (u v : LogDirichletSpace E Ω hΩ) :
    logDirichletForm u (c • v) = c * logDirichletForm u v := by
  rw [logDirichletForm_symm, logDirichletForm_smul_left, logDirichletForm_symm]

@[simp] theorem logDirichletForm_zero_left [Nontrivial E] (v : LogDirichletSpace E Ω hΩ) :
    logDirichletForm 0 v = 0 := by simpa using logDirichletForm_smul_left (0 : ℝ) 0 v

@[simp] theorem logDirichletForm_zero_right [Nontrivial E] (u : LogDirichletSpace E Ω hΩ) :
    logDirichletForm u 0 = 0 := by rw [logDirichletForm_symm, logDirichletForm_zero_left]

theorem logDirichletForm_neg_left [Nontrivial E] (u v : LogDirichletSpace E Ω hΩ) :
    logDirichletForm (-u) v = -logDirichletForm u v := by
  simpa using logDirichletForm_smul_left (-1 : ℝ) u v

theorem logDirichletForm_neg_right [Nontrivial E] (u v : LogDirichletSpace E Ω hΩ) :
    logDirichletForm u (-v) = -logDirichletForm u v := by
  simpa using logDirichletForm_smul_right (-1 : ℝ) u v

theorem logDirichletForm_sub_left [Nontrivial E] (u₁ u₂ v : LogDirichletSpace E Ω hΩ) :
    logDirichletForm (u₁ - u₂) v = logDirichletForm u₁ v - logDirichletForm u₂ v := by
  rw [sub_eq_add_neg, logDirichletForm_add_left, logDirichletForm_neg_left, sub_eq_add_neg]

theorem logDirichletForm_sub_right [Nontrivial E] (u v₁ v₂ : LogDirichletSpace E Ω hΩ) :
    logDirichletForm u (v₁ - v₂) = logDirichletForm u v₁ - logDirichletForm u v₂ := by
  rw [sub_eq_add_neg, logDirichletForm_add_right, logDirichletForm_neg_right, sub_eq_add_neg]

/-- Uniform $L^2$-perturbation bound
$|\mathcal{E}_L(u, v) - \langle u, v \rangle_{\mathbb{H}(\Omega)}| \le
C \|u\|_{L^2} \|v\|_{L^2}$. -/
theorem exists_abs_logDirichletForm_sub_inner_le [Nontrivial E] (hΩ : Bornology.IsBounded Ω) :
    ∃ C > 0, ∀ u v : LogDirichletSpace E Ω hΩ,
      |logDirichletForm u v - ⟪u, v⟫_ℝ| ≤ C * ‖u.toLp‖ * ‖v.toLp‖ := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : E)
  let hcb : Bornology.IsBounded (closedBall (0 : E) R) := isBounded_closedBall
  let lift : LogDirichletSpace E Ω hΩ → LogDirichletSpace E (closedBall (0 : E) R) hcb :=
    fun w ↦
      { toLp := w.toLp
        ae_zero_outside := by
          filter_upwards [w.ae_zero_outside] with x hx hnot
          exact hx fun hm ↦ hnot (hR hm)
        eLogEnergy_lt_top := w.eLogEnergy_lt_top }
  let C : ℝ := logLaplacianConst (Module.finrank ℝ E) * volume.real (closedBall (0 : E) R) +
    |logLaplacianShift (Module.finrank ℝ E)| + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ volume.real (closedBall (0 : E) R) := measureReal_nonneg
    have : 0 ≤ logLaplacianConst (Module.finrank ℝ E) :=
      (logLaplacianConst_pos finrank_pos).le
    dsimp [C]; positivity
  refine ⟨C, hC_pos, fun u v ↦ ?_⟩
  have hfar : farBilinearForm u v = farBilinearForm (lift u) (lift v) := rfl
  have h1 := abs_farBilinearForm_le_volume isClosed_closedBall.measurableSet (lift u) (lift v)
  rw [← hfar] at h1
  have h2 : |logLaplacianShift (Module.finrank ℝ E) * ⟪u.toLp, v.toLp⟫_ℝ| ≤
      |logLaplacianShift (Module.finrank ℝ E)| * ‖u.toLp‖ * ‖v.toLp‖ := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u.toLp v.toLp) (abs_nonneg _)
  have heq : logDirichletForm u v - ⟪u, v⟫_ℝ =
      -farBilinearForm u v + logLaplacianShift (Module.finrank ℝ E) * ⟪u.toLp, v.toLp⟫_ℝ := by
    rw [logDirichletForm_def, ← inner_eq]; ring
  rw [heq]
  calc |-farBilinearForm u v + logLaplacianShift (Module.finrank ℝ E) * ⟪u.toLp, v.toLp⟫_ℝ|
      ≤ |-farBilinearForm u v| +
          |logLaplacianShift (Module.finrank ℝ E) * ⟪u.toLp, v.toLp⟫_ℝ| := abs_add_le _ _
    _ = |farBilinearForm u v| +
          |logLaplacianShift (Module.finrank ℝ E) * ⟪u.toLp, v.toLp⟫_ℝ| := by rw [abs_neg]
    _ ≤ C * ‖u.toLp‖ * ‖v.toLp‖ := by
        have hnn : 0 ≤ ‖u.toLp‖ * ‖v.toLp‖ := by positivity
        dsimp [C] at *; nlinarith

/-- Continuous bilinear map packaging `logDirichletForm`. -/
def logDirichletFormCLM [Nontrivial E] (hΩ : Bornology.IsBounded Ω) :
    LogDirichletSpace E Ω hΩ →L[ℝ] LogDirichletSpace E Ω hΩ →L[ℝ] ℝ :=
  let hpert := exists_abs_logDirichletForm_sub_inner_le hΩ
  let K : ℝ := 1 + hpert.choose * ‖toL2CLM E Ω hΩ‖ ^ 2
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ logDirichletForm u v
          map_add' := logDirichletForm_add_right u
          map_smul' := fun c v ↦ by simp [logDirichletForm_smul_right] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ logDirichletForm_add_left u₁ u₂ v
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by simp [logDirichletForm_smul_left] }
    K fun u v ↦ by
      rw [Real.norm_eq_abs]
      have h1 := hpert.choose_spec.2 u v
      have h2 : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      have hu : ‖u.toLp‖ ≤ ‖toL2CLM E Ω hΩ‖ * ‖u‖ := by
        simpa [toL2CLM_apply] using (toL2CLM E Ω hΩ).le_opNorm u
      have hv : ‖v.toLp‖ ≤ ‖toL2CLM E Ω hΩ‖ * ‖v‖ := by
        simpa [toL2CLM_apply] using (toL2CLM E Ω hΩ).le_opNorm v
      have hprod : hpert.choose * ‖u.toLp‖ * ‖v.toLp‖ ≤
          hpert.choose * ‖toL2CLM E Ω hΩ‖ ^ 2 * ‖u‖ * ‖v‖ := by
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul hu hv (norm_nonneg _) (by positivity)) hpert.choose_spec.1.le
        linarith [show hpert.choose * (‖u.toLp‖ * ‖v.toLp‖) = hpert.choose * ‖u.toLp‖ * ‖v.toLp‖
          by ring, show hpert.choose * ((‖toL2CLM E Ω hΩ‖ * ‖u‖) * (‖toL2CLM E Ω hΩ‖ * ‖v‖)) =
          hpert.choose * ‖toL2CLM E Ω hΩ‖ ^ 2 * ‖u‖ * ‖v‖ by ring]
      have htri : |logDirichletForm u v| ≤ |logDirichletForm u v - ⟪u, v⟫_ℝ| + |⟪u, v⟫_ℝ| := by
        simpa [sub_add_cancel] using abs_add_le (logDirichletForm u v - ⟪u, v⟫_ℝ) ⟪u, v⟫_ℝ
      dsimp [K]; linarith

@[simp] theorem logDirichletFormCLM_apply [Nontrivial E] (u v : LogDirichletSpace E Ω hΩ) :
    logDirichletFormCLM hΩ u v = logDirichletForm u v := by rw [logDirichletFormCLM]; rfl

theorem hasFDerivAt_logDirichletForm_self [Nontrivial E] (u : LogDirichletSpace E Ω hΩ) :
    HasFDerivAt (fun w : LogDirichletSpace E Ω hΩ ↦ logDirichletForm w w)
      ((2 : ℝ) • logDirichletFormCLM hΩ u) u := by
  have hd := (logDirichletFormCLM hΩ).hasFDerivAt_of_bilinear
    (hasFDerivAt_id u) (hasFDerivAt_id u)
  have hd' : HasFDerivAt (fun w : LogDirichletSpace E Ω hΩ ↦ logDirichletForm w w)
      ((logDirichletFormCLM hΩ).precompR _ u (ContinuousLinearMap.id ℝ _) +
        (logDirichletFormCLM hΩ).precompL _ (ContinuousLinearMap.id ℝ _) u) u := by
    simpa [logDirichletFormCLM_apply] using hd
  refine hd'.congr_fderiv ?_
  ext v
  simp [logDirichletFormCLM_apply, logDirichletForm_symm v u, two_mul]

theorem contDiff_logDirichletForm_self [Nontrivial E] {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun w : LogDirichletSpace E Ω hΩ ↦ logDirichletForm w w) := by
  have heq : (fun w : LogDirichletSpace E Ω hΩ ↦ logDirichletForm w w) =
      (fun p : LogDirichletSpace E Ω hΩ × LogDirichletSpace E Ω hΩ ↦
        logDirichletFormCLM hΩ p.1 p.2) ∘ fun w ↦ (w, w) := by
    ext w; simp [logDirichletFormCLM_apply]
  rw [heq]
  exact ((logDirichletFormCLM hΩ).isBoundedBilinearMap.contDiff).comp
    (contDiff_id.prodMk contDiff_id)

/-- **Coercivity of $\mathcal{E}_L$ modulo $L^2$** (Hernández-Santamaría–Saldaña *Calc. Var.* 61
(2022), Lemma 3.4): `‖u‖ ^ 2 ≤ logDirichletForm u u + C * ‖u.toLp‖ ^ 2`. -/
theorem exists_norm_sq_le_logDirichletForm_add [Nontrivial E] (hΩ : Bornology.IsBounded Ω) :
    ∃ C > 0, ∀ u : LogDirichletSpace E Ω hΩ,
      ‖u‖ ^ 2 ≤ logDirichletForm u u + C * ‖u.toLp‖ ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_logDirichletForm_sub_inner_le hΩ
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have h := (abs_le.mp (hC u u)).1
  rw [real_inner_self_eq_norm_sq] at h
  linarith [show C * ‖u.toLp‖ * ‖u.toLp‖ = C * ‖u.toLp‖ ^ 2 by ring]

/-- **$(S)$-property of $\mathcal{E}_L$**: if `u k ⇀ u₀` weakly in $\mathbb{H}(\Omega)$,
`(u k).toLp → u₀.toLp` strongly in $L^2(E)$, and $\mathcal{E}_L(u_k, u_k - u_0) \to 0$, then
`u k → u₀` strongly in $\mathbb{H}(\Omega)$. -/
theorem tendsto_of_weak_and_logDirichletForm_sub [Nontrivial E]
    {u : ℕ → LogDirichletSpace E Ω hΩ} {u₀ : LogDirichletSpace E Ω hΩ}
    (hwk : ∀ v : LogDirichletSpace E Ω hΩ, Tendsto (fun k ↦ ⟪u k, v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ))
    (hL2 : Tendsto (fun k ↦ (u k).toLp) atTop (𝓝 u₀.toLp))
    (hform : Tendsto (fun k ↦ logDirichletForm (u k) (u k - u₀)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 u₀) := by
  obtain ⟨C, _, hC⟩ := exists_abs_logDirichletForm_sub_inner_le hΩ
  have hdiff_L2 : Tendsto (fun k ↦ ‖(u k - u₀).toLp‖) atTop (𝓝 0) := by
    simpa [toLp_sub] using tendsto_iff_norm_sub_tendsto_zero.mp hL2
  have hu_L2_norm : Tendsto (fun k ↦ ‖(u k).toLp‖) atTop (𝓝 ‖u₀.toLp‖) := hL2.norm
  have hpert_abs : Tendsto
      (fun k ↦ |logDirichletForm (u k) (u k - u₀) - ⟪u k, u k - u₀⟫_ℝ|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ hC (u k) (u k - u₀)) ?_
    simpa using (hu_L2_norm.const_mul C).mul hdiff_L2
  have hpert_zero : Tendsto
      (fun k ↦ logDirichletForm (u k) (u k - u₀) - ⟪u k, u k - u₀⟫_ℝ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hpert_abs)
  have hinner_uk : Tendsto (fun k ↦ ⟪u k, u k - u₀⟫_ℝ) atTop (𝓝 0) := by
    simpa using hform.sub hpert_zero
  have hinner_u₀ : Tendsto (fun k ↦ ⟪u₀, u k - u₀⟫_ℝ) atTop (𝓝 0) := by
    have h1 := hwk u₀
    have heq : (fun k ↦ ⟪u₀, u k - u₀⟫_ℝ) = fun k ↦ ⟪u k, u₀⟫_ℝ - ⟪u₀, u₀⟫_ℝ := by
      ext k; rw [inner_sub_right, real_inner_comm u₀ (u k)]
    rw [heq, show (0 : ℝ) = ⟪u₀, u₀⟫_ℝ - ⟪u₀, u₀⟫_ℝ by ring]
    exact h1.sub tendsto_const_nhds
  have hnorm_sq : Tendsto (fun k ↦ ‖u k - u₀‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun k ↦ ‖u k - u₀‖ ^ 2) = fun k ↦ ⟪u k, u k - u₀⟫_ℝ - ⟪u₀, u k - u₀⟫_ℝ := by
      ext k; rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    rw [heq, show (0 : ℝ) = 0 - 0 by ring]
    exact hinner_uk.sub hinner_u₀
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖u k - u₀‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq
  have hcongr : (fun k ↦ Real.sqrt (‖u k - u₀‖ ^ 2)) = fun k ↦ ‖u k - u₀‖ := by
    ext k; exact Real.sqrt_sq (norm_nonneg _)
  rwa [hcongr, Real.sqrt_zero] at hsqrt

private lemma ae_posNeg_kernel_eq_add (u : LogDirichletSpace E Ω hΩ) :
    (fun p : E × E ↦
      posPart u p.1 * negPart u p.2 * logNearKernel E (p.1 - p.2) +
        posPart u p.1 * negPart u p.2 * logFarKernel E (p.1 - p.2))
      =ᵐ[volume]
    fun p : E × E ↦
      posPart u p.1 * negPart u p.2 * (‖p.1 - p.2‖ ^ Module.finrank ℝ E)⁻¹ := by
  rw [Measure.volume_eq_prod E E]
  filter_upwards [QuasiMeasurePreserving.ae_eq_comp
    Measure.quasiMeasurePreserving_fst (coeFn_posPart u),
    QuasiMeasurePreserving.ae_eq_comp
      Measure.quasiMeasurePreserving_snd (coeFn_negPart u)] with p h1 h2
  dsimp at h1 h2 ⊢
  by_cases hne : p.1 - p.2 = 0
  · have hzero : posPart u p.1 * negPart u p.2 = 0 := by
      rw [h1, h2, sub_eq_zero.mp hne]
      rcases le_total 0 (u p.2) with h | h
      · rw [max_eq_right (by linarith : -u p.2 ≤ 0), mul_zero]
      · rw [max_eq_right h, zero_mul]
    simp only [hzero, zero_mul, add_zero]
  · rw [← mul_add, logNearKernel_add_logFarKernel hne]

/-- Integrability of the full nonlocal positive-negative cross interaction
$u^+(x) u^-(y) \|x - y\|^{-d}$ on $E \times E$. -/
theorem integrable_posNeg_kernel (u : LogDirichletSpace E Ω hΩ) :
    Integrable (fun p : E × E ↦
      posPart u p.1 * negPart u p.2 * (‖p.1 - p.2‖ ^ Module.finrank ℝ E)⁻¹) volume := by
  have hp_far : Integrable (fun p : E × E ↦
      posPart u p.1 * negPart u p.2 * logFarKernel E (p.1 - p.2)) volume :=
    integrable_farField_mul (posPart u) (negPart u)
  have hae_near : ∀ᵐ p : E × E ∂volume,
      0 ≤ posPart u p.1 * negPart u p.2 * logNearKernel E (p.1 - p.2) ∧
      posPart u p.1 * negPart u p.2 * logNearKernel E (p.1 - p.2) ≤
        (u p.1 - u p.2) ^ 2 * logNearKernel E (p.1 - p.2) := by
    rw [Measure.volume_eq_prod E E]
    filter_upwards [QuasiMeasurePreserving.ae_eq_comp
      Measure.quasiMeasurePreserving_fst (coeFn_posPart u),
      QuasiMeasurePreserving.ae_eq_comp
        Measure.quasiMeasurePreserving_snd (coeFn_negPart u)] with p h1 k2
    dsimp at h1 k2
    rw [h1, k2]
    have hk := logNearKernel_nonneg (p.1 - p.2)
    refine ⟨by positivity, mul_le_mul_of_nonneg_right ?_ hk⟩
    rcases le_total 0 (u p.1) with ha | ha <;> rcases le_total 0 (u p.2) with hb | hb
    · rw [max_eq_right (by linarith : -u p.2 ≤ 0), mul_zero]; exact sq_nonneg _
    · rw [max_eq_left ha, max_eq_left (by linarith : 0 ≤ -u p.2)]
      nlinarith [sq_nonneg (u p.1), sq_nonneg (u p.2)]
    · rw [max_eq_right ha, zero_mul]; exact sq_nonneg _
    · rw [max_eq_right ha, zero_mul]; exact sq_nonneg _
  have hmeas_near : AEStronglyMeasurable (fun p : E × E ↦
      posPart u p.1 * negPart u p.2 * logNearKernel E (p.1 - p.2)) volume := by
    rw [Measure.volume_eq_prod E E]
    have h1 := (aemeasurable_coe (posPart u)).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    have h2 := (aemeasurable_coe (negPart u)).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    exact ((h1.mul h2).mul
      (measurable_logNearKernel.aemeasurable.comp_measurable measurable_sub)).aestronglyMeasurable
  have hint_dom : Integrable
      (fun p : E × E ↦ (u p.1 - u p.2) ^ 2 * logNearKernel E (p.1 - p.2)) volume :=
    (integrable_nearField_diff_mul u u).congr (.of_forall fun p ↦ by dsimp; ring)
  have hp_near : Integrable (fun p : E × E ↦
      posPart u p.1 * negPart u p.2 * logNearKernel E (p.1 - p.2)) volume := by
    refine hint_dom.mono' hmeas_near ?_
    filter_upwards [hae_near] with p ⟨hnn, hle⟩
    rwa [Real.norm_of_nonneg hnn]
  exact (hp_near.add hp_far).congr (ae_posNeg_kernel_eq_add u)

/-- Nonnegative nonlocal cross-interaction functional
$$h(u^+, u^-) = c_d \iint_{E \times E} \frac{u^+(x) u^-(y)}{\|x - y\|^d}\,dx\,dy \ge 0.$$ -/
@[expose] def posNegInteraction (u : LogDirichletSpace E Ω hΩ) : ℝ :=
  logLaplacianConst (Module.finrank ℝ E) *
    ∫ p : E × E, posPart u p.1 * negPart u p.2 * (‖p.1 - p.2‖ ^ Module.finrank ℝ E)⁻¹

theorem posNegInteraction_def (u : LogDirichletSpace E Ω hΩ) :
    posNegInteraction u = logLaplacianConst (Module.finrank ℝ E) *
      ∫ p : E × E, posPart u p.1 * negPart u p.2 * (‖p.1 - p.2‖ ^ Module.finrank ℝ E)⁻¹ := rfl

theorem posNegInteraction_nonneg [Nontrivial E] (u : LogDirichletSpace E Ω hΩ) :
    0 ≤ posNegInteraction u := by
  rw [posNegInteraction_def]
  refine mul_nonneg (logLaplacianConst_pos finrank_pos).le (integral_nonneg_of_ae ?_)
  rw [Measure.volume_eq_prod E E]
  have hp1 := QuasiMeasurePreserving.ae_eq_comp
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    (coeFn_posPart u)
  have hn2 := QuasiMeasurePreserving.ae_eq_comp
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    (coeFn_negPart u)
  filter_upwards [hp1, hn2] with p h1 h2
  dsimp at h1 h2 ⊢; rw [h1, h2]; positivity

theorem posNegInteraction_neg (u : LogDirichletSpace E Ω hΩ) :
    posNegInteraction (-u) = posNegInteraction u := by
  rw [posNegInteraction_def, posNegInteraction_def, posPart_neg, negPart_neg]
  congr 1
  have hint1 : Integrable
      (fun p : E × E ↦ negPart u p.1 * posPart u p.2 * (‖p.1 - p.2‖ ^ Module.finrank ℝ E)⁻¹)
      ((volume : Measure E).prod (volume : Measure E)) := by
    have h := integrable_posNeg_kernel (-u)
    rw [posPart_neg, negPart_neg] at h
    simpa [Measure.volume_eq_prod E E] using h
  have hint : Integrable
      (fun p : E × E ↦ posPart u p.1 * negPart u p.2 * (‖p.1 - p.2‖ ^ Module.finrank ℝ E)⁻¹)
      ((volume : Measure E).prod (volume : Measure E)) := by
    simpa [Measure.volume_eq_prod E E] using integrable_posNeg_kernel u
  rw [Measure.volume_eq_prod E E, integral_prod_symm _ hint1, integral_prod _ hint]
  refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
  dsimp; rw [norm_sub_rev]; ring

/-- Exact cross-bilinear identity $\mathcal{E}_L(u^+, u^-) = -h(u^+, u^-)$. -/
theorem logDirichletForm_posPart_negPart (u : LogDirichletSpace E Ω hΩ) :
    logDirichletForm (posPart u) (negPart u) = -posNegInteraction u := by
  rw [logDirichletForm_def, inner_posPart_negPart, mul_zero, add_zero, nearBilinearForm_def,
    farBilinearForm_def, posNegInteraction_def]
  have hae_prod : ∀ᵐ p : E × E ∂volume,
      (posPart u p.1 - posPart u p.2) * (negPart u p.1 - negPart u p.2) =
        -(posPart u p.1 * negPart u p.2 + posPart u p.2 * negPart u p.1) := by
    rw [Measure.volume_eq_prod E E]
    filter_upwards [
      QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst (coeFn_posPart u),
      QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd (coeFn_posPart u),
      QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst (coeFn_negPart u),
      QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd (coeFn_negPart u)]
      with p h1 h2 k1 k2
    dsimp at h1 h2 k1 k2 ⊢
    have z1 : posPart u p.1 * negPart u p.1 = 0 := by
      rw [h1, k1]
      rcases le_total 0 (u p.1) with h | h
      · rw [max_eq_right (by linarith : -u p.1 ≤ 0), mul_zero]
      · rw [max_eq_right h, zero_mul]
    have z2 : posPart u p.2 * negPart u p.2 = 0 := by
      rw [h2, k2]
      rcases le_total 0 (u p.2) with h | h
      · rw [max_eq_right (by linarith : -u p.2 ≤ 0), mul_zero]
      · rw [max_eq_right h, zero_mul]
    nlinarith [z1, z2]
  have hp_near1 : Integrable (fun p : E × E ↦
      posPart u p.1 * negPart u p.2 * logNearKernel E (p.1 - p.2)) volume := by
    refine ((integrable_posNeg_kernel u).abs).mono' ?_ (.of_forall fun p ↦ ?_)
    · rw [Measure.volume_eq_prod E E]
      have h1 := (aemeasurable_coe (posPart u)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
          (ν := (volume : Measure E)))
      have h2 := (aemeasurable_coe (negPart u)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
          (ν := (volume : Measure E)))
      exact ((h1.mul h2).mul
        (measurable_logNearKernel.aemeasurable.comp_measurable measurable_sub)
        ).aestronglyMeasurable
    · dsimp
      by_cases hne : p.1 - p.2 = 0
      · have h0 : posPart u p.1 * negPart u p.2 * logNearKernel E (p.1 - p.2) = 0 := by
          simp [hne, logNearKernel_zero]
        rw [h0, abs_zero]
        positivity
      · have hnn := logFarKernel_nonneg (p.1 - p.2)
        have hn1 := logNearKernel_nonneg (p.1 - p.2)
        rw [← logNearKernel_add_logFarKernel hne]
        simp only [abs_mul, abs_of_nonneg hn1, abs_of_nonneg (add_nonneg hn1 hnn)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn) (by positivity)
  have hp_near1_prod : Integrable (fun p : E × E ↦
      posPart u p.1 * negPart u p.2 * logNearKernel E (p.1 - p.2))
      ((volume : Measure E).prod (volume : Measure E)) := by
    simpa [Measure.volume_eq_prod E E] using hp_near1
  have hp_near2_prod : Integrable (fun p : E × E ↦
      posPart u p.2 * negPart u p.1 * logNearKernel E (p.1 - p.2))
      ((volume : Measure E).prod (volume : Measure E)) :=
    (hp_near1_prod.swap).congr (.of_forall fun p ↦ by
      dsimp; rw [← logNearKernel_neg (p.1 - p.2), neg_sub])
  have hp_near2 : Integrable (fun p : E × E ↦
      posPart u p.2 * negPart u p.1 * logNearKernel E (p.1 - p.2)) volume := by
    rwa [Measure.volume_eq_prod E E]
  have hp_near_symm : (∫ p : E × E, posPart u p.2 * negPart u p.1 * logNearKernel E (p.1 - p.2)) =
      ∫ p : E × E, posPart u p.1 * negPart u p.2 * logNearKernel E (p.1 - p.2) := by
    rw [Measure.volume_eq_prod E E, integral_prod_symm _ hp_near2_prod,
      integral_prod _ hp_near1_prod]
    refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
    dsimp; rw [← logNearKernel_neg (y - x), neg_sub]
  have hnear_eq : (∫ p : E × E, (posPart u p.1 - posPart u p.2) *
      (negPart u p.1 - negPart u p.2) * logNearKernel E (p.1 - p.2)) =
      -2 * ∫ p : E × E, posPart u p.1 * negPart u p.2 * logNearKernel E (p.1 - p.2) := by
    have hcongr : (∫ p : E × E, (posPart u p.1 - posPart u p.2) *
        (negPart u p.1 - negPart u p.2) * logNearKernel E (p.1 - p.2)) =
        ∫ p : E × E, -(posPart u p.1 * negPart u p.2 * logNearKernel E (p.1 - p.2) +
          posPart u p.2 * negPart u p.1 * logNearKernel E (p.1 - p.2)) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_prod] with p hp; rw [hp]; ring
    rw [hcongr, integral_neg, integral_add hp_near1 hp_near2, hp_near_symm]; ring
  have hsum_int : (∫ p : E × E, posPart u p.1 * negPart u p.2 *
      (‖p.1 - p.2‖ ^ Module.finrank ℝ E)⁻¹) =
      (∫ p : E × E, posPart u p.1 * negPart u p.2 * logNearKernel E (p.1 - p.2)) +
        ∫ p : E × E, posPart u p.1 * negPart u p.2 * logFarKernel E (p.1 - p.2) := by
    rw [← integral_add hp_near1 (integrable_farField_mul (posPart u) (negPart u))]
    exact integral_congr_ae (ae_posNeg_kernel_eq_add u).symm
  rw [hnear_eq, hsum_int]; ring

theorem logDirichletForm_self_posPart [Nontrivial E] (u : LogDirichletSpace E Ω hΩ) :
    logDirichletForm u (posPart u) =
      logDirichletForm (posPart u) (posPart u) + posNegInteraction u := by
  calc logDirichletForm u (posPart u)
      = logDirichletForm (posPart u - negPart u) (posPart u) :=
        congrFun (congrArg logDirichletForm (posPart_sub_negPart u).symm) (posPart u)
    _ = logDirichletForm (posPart u) (posPart u) + posNegInteraction u := by
        rw [logDirichletForm_sub_left, logDirichletForm_symm (negPart u) (posPart u),
          logDirichletForm_posPart_negPart]
        ring

theorem logDirichletForm_self_negPart [Nontrivial E] (u : LogDirichletSpace E Ω hΩ) :
    logDirichletForm u (negPart u) =
      -(logDirichletForm (negPart u) (negPart u) + posNegInteraction u) := by
  calc logDirichletForm u (negPart u)
      = logDirichletForm (posPart u - negPart u) (negPart u) :=
        congrFun (congrArg logDirichletForm (posPart_sub_negPart u).symm) (negPart u)
    _ = -(logDirichletForm (negPart u) (negPart u) + posNegInteraction u) := by
        rw [logDirichletForm_sub_left, logDirichletForm_posPart_negPart]
        ring

theorem logDirichletForm_self_eq_pos_add_neg [Nontrivial E] (u : LogDirichletSpace E Ω hΩ) :
    logDirichletForm u u =
      logDirichletForm (posPart u) (posPart u) + logDirichletForm (negPart u) (negPart u) +
        2 * posNegInteraction u := by
  calc logDirichletForm u u
      = logDirichletForm u (posPart u - negPart u) :=
        congrArg (logDirichletForm u) (posPart_sub_negPart u).symm
    _ = logDirichletForm (posPart u) (posPart u) + logDirichletForm (negPart u) (negPart u) +
          2 * posNegInteraction u := by
        rw [logDirichletForm_sub_right, logDirichletForm_self_posPart,
          logDirichletForm_self_negPart]
        ring

theorem logDirichletForm_pos_add_neg_le [Nontrivial E] (u : LogDirichletSpace E Ω hΩ) :
    logDirichletForm (posPart u) (posPart u) + logDirichletForm (negPart u) (negPart u) ≤
      logDirichletForm u u := by
  rw [logDirichletForm_self_eq_pos_add_neg u]; linarith [posNegInteraction_nonneg u]

theorem logDirichletForm_absPart_eq [Nontrivial E] (u : LogDirichletSpace E Ω hΩ) :
    logDirichletForm (absPart u) (absPart u) =
      logDirichletForm u u - 4 * posNegInteraction u := by
  have habs_eq : absPart u = posPart u + negPart u := by
    apply toLp_injective
    rw [toLp_add]
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_absPart u, Lp.coeFn_add (posPart u).toLp (negPart u).toLp,
      coeFn_posPart u, coeFn_negPart u] with x ha hadd hp hn
    rw [ha, hadd, Pi.add_apply, ← coe_apply, ← coe_apply, hp, hn]
    rcases le_total 0 (u x) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
  rw [habs_eq, logDirichletForm_add_left, logDirichletForm_add_right, logDirichletForm_add_right,
    logDirichletForm_symm (negPart u) (posPart u), logDirichletForm_posPart_negPart,
    logDirichletForm_self_eq_pos_add_neg u]
  ring

/-- **Strict positivity of the nonlocal cross-interaction**: whenever $u$ changes sign (`posPart u ≠
0` and `negPart u ≠ 0`), `0 < posNegInteraction u`. -/
theorem posNegInteraction_pos [Nontrivial E] {u : LogDirichletSpace E Ω hΩ}
    (hpos : posPart u ≠ 0) (hneg : negPart u ≠ 0) :
    0 < posNegInteraction u := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_ball (0 : E)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right R₀ 1)
  have hΩ_R : Ω ⊆ ball (0 : E) R := hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  have h1B : MemLp ((ball (0 : E) R).indicator fun _ : E ↦ (1 : ℝ)) 2 volume :=
    memLp_indicator_const 2 isOpen_ball.measurableSet.nullMeasurableSet 1
      (Or.inr measure_ball_lt_top.ne)
  have hint_B : IntegrableOn (posPart u : E → ℝ) (ball (0 : E) R) volume := by
    refine (integrable_indicator_iff isOpen_ball.measurableSet).mp ?_
    refine (h1B.integrable_mul (Lp.memLp (posPart u).toLp)).congr (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ ball (0 : E) R <;> simp [hx]
  have hint_Bn : IntegrableOn (negPart u : E → ℝ) (ball (0 : E) R) volume := by
    refine (integrable_indicator_iff isOpen_ball.measurableSet).mp ?_
    refine (h1B.integrable_mul (Lp.memLp (negPart u).toLp)).congr (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball (0 : E) R <;> simp [hy]
  have hp_int_pos : 0 < ∫ x : E, (posPart u x) ^ 2 := by
    have hne : ‖(posPart u).toLp‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hpos (toLp_injective h)
    have hsq : 0 < ‖(posPart u).toLp‖ ^ 2 := sq_pos_of_ne_zero hne
    have hc : (∫ x : E, ⟪((posPart u).toLp : E → ℝ) x, ((posPart u).toLp : E → ℝ) x⟫_ℝ) =
        ∫ x : E, (posPart u x) ^ 2 :=
      integral_congr_ae (.of_forall fun _ ↦ by simp [sq])
    rwa [← real_inner_self_eq_norm_sq, L2.inner_def, hc] at hsq
  have hn_int_pos : 0 < ∫ x : E, (negPart u x) ^ 2 := by
    have hne : ‖(negPart u).toLp‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hneg (toLp_injective h)
    have hsq : 0 < ‖(negPart u).toLp‖ ^ 2 := sq_pos_of_ne_zero hne
    have hc : (∫ x : E, ⟪((negPart u).toLp : E → ℝ) x, ((negPart u).toLp : E → ℝ) x⟫_ℝ) =
        ∫ x : E, (negPart u x) ^ 2 :=
      integral_congr_ae (.of_forall fun _ ↦ by simp [sq])
    rwa [← real_inner_self_eq_norm_sq, L2.inner_def, hc] at hsq
  have hp_L1_pos : 0 < ∫ x in ball (0 : E) R, posPart u x := by
    by_contra hle
    push Not at hle
    have hnn : ∀ᵐ x ∂(volume.restrict (ball (0 : E) R)), 0 ≤ posPart u x := by
      filter_upwards [ae_restrict_of_ae (coeFn_posPart u)] with x hx
      rw [hx]; positivity
    have hae0 : ∀ᵐ x ∂(volume.restrict (ball (0 : E) R)), posPart u x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint_B).mp
        (le_antisymm hle (integral_nonneg_of_ae hnn))
    have hae_all : (posPart u : E → ℝ) =ᵐ[volume] 0 := by
      rw [ae_restrict_iff' isOpen_ball.measurableSet] at hae0
      filter_upwards [hae0, (posPart u).ae_zero_outside] with x hx1 hx2
      by_cases hm : x ∈ ball (0 : E) R
      · exact hx1 hm
      · exact hx2 fun h ↦ hm (hΩ_R h)
    have : ∫ x : E, (posPart u x) ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_all] with x hx; dsimp at hx ⊢; rw [hx, zero_pow two_ne_zero]
    linarith
  have hn_L1_pos : 0 < ∫ y in ball (0 : E) R, negPart u y := by
    by_contra hle
    push Not at hle
    have hnn : ∀ᵐ y ∂(volume.restrict (ball (0 : E) R)), 0 ≤ negPart u y := by
      filter_upwards [ae_restrict_of_ae (coeFn_negPart u)] with y hy
      rw [hy]; positivity
    have hae0 : ∀ᵐ y ∂(volume.restrict (ball (0 : E) R)), negPart u y = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint_Bn).mp
        (le_antisymm hle (integral_nonneg_of_ae hnn))
    have hae_all : (negPart u : E → ℝ) =ᵐ[volume] 0 := by
      rw [ae_restrict_iff' isOpen_ball.measurableSet] at hae0
      filter_upwards [hae0, (negPart u).ae_zero_outside] with y hy1 hy2
      by_cases hm : y ∈ ball (0 : E) R
      · exact hy1 hm
      · exact hy2 fun h ↦ hm (hΩ_R h)
    have : ∫ y : E, (negPart u y) ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_all] with y hy; dsimp at hy ⊢; rw [hy, zero_pow two_ne_zero]
    linarith
  have hcd : 0 < logLaplacianConst (Module.finrank ℝ E) := logLaplacianConst_pos finrank_pos
  rw [posNegInteraction_def]
  refine mul_pos hcd ?_
  let c₀ : ℝ := ((2 * R) ^ Module.finrank ℝ E)⁻¹
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hdiag_null : volume {p : E × E | p.1 = p.2} = 0 := by
    rw [Measure.volume_eq_prod E E]
    have hm : MeasurableSet {p : E × E | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    rw [Measure.prod_apply hm]
    simp
  have hprod_pos : 0 < c₀ * ((∫ x in ball (0 : E) R, posPart u x) *
      ∫ y in ball (0 : E) R, negPart u y) := mul_pos hc₀ (mul_pos hp_L1_pos hn_L1_pos)
  refine lt_of_lt_of_le hprod_pos ?_
  have hrect_eq : c₀ * ((∫ x in ball (0 : E) R, posPart u x) *
      ∫ y in ball (0 : E) R, negPart u y) =
      ∫ p in ball (0 : E) R ×ˢ ball (0 : E) R, c₀ * (posPart u p.1 * negPart u p.2) := by
    rw [Measure.volume_eq_prod E E, ← Measure.prod_restrict,
      ← integral_prod_mul (posPart u : E → ℝ) (negPart u : E → ℝ), integral_const_mul]
  rw [hrect_eq]
  calc ∫ p in ball (0 : E) R ×ˢ ball (0 : E) R, c₀ * (posPart u p.1 * negPart u p.2)
      ≤ ∫ p in ball (0 : E) R ×ˢ ball (0 : E) R,
          posPart u p.1 * negPart u p.2 * (‖p.1 - p.2‖ ^ Module.finrank ℝ E)⁻¹ := by
        have hm_rect : MeasurableSet (ball (0 : E) R ×ˢ ball (0 : E) R) :=
          isOpen_ball.measurableSet.prod isOpen_ball.measurableSet
        have hint_lhs : IntegrableOn
            (fun p : E × E ↦ c₀ * (posPart u p.1 * negPart u p.2))
            (ball (0 : E) R ×ˢ ball (0 : E) R) volume := by
          dsimp [IntegrableOn]
          rw [Measure.volume_eq_prod E E, ← Measure.prod_restrict]
          exact (hint_B.mul_prod hint_Bn).const_mul c₀
        refine setIntegral_mono_ae_restrict hint_lhs
          (integrable_posNeg_kernel u).integrableOn ?_
        have hne_diag : ∀ᵐ p : E × E ∂volume, p.1 ≠ p.2 := by
          rwa [ae_iff, show {p : E × E | ¬p.1 ≠ p.2} = {p : E × E | p.1 = p.2} by ext; simp]
        have hp1 : ∀ᵐ p : E × E ∂volume, 0 ≤ posPart u p.1 * negPart u p.2 := by
          rw [Measure.volume_eq_prod E E]
          filter_upwards [QuasiMeasurePreserving.ae_eq_comp
            (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
              (ν := (volume : Measure E))) (coeFn_posPart u),
            QuasiMeasurePreserving.ae_eq_comp
            (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
              (ν := (volume : Measure E))) (coeFn_negPart u)]
            with p h1 h2
          dsimp at h1 h2 ⊢; rw [h1, h2]; positivity
        filter_upwards [ae_restrict_mem hm_rect, ae_restrict_of_ae hne_diag,
          ae_restrict_of_ae hp1] with p hp hne hnn
        have hdist_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hdist_le : ‖p.1 - p.2‖ ≤ 2 * R := by
          calc ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
            _ ≤ R + R := add_le_add (mem_ball_zero_iff.mp hp.1).le (mem_ball_zero_iff.mp hp.2).le
            _ = 2 * R := by ring
        have hinv : c₀ ≤ (‖p.1 - p.2‖ ^ Module.finrank ℝ E)⁻¹ :=
          inv_anti₀ (pow_pos hdist_pos _) (pow_le_pow_left₀ hdist_pos.le hdist_le _)
        calc c₀ * (posPart u p.1 * negPart u p.2)
            = posPart u p.1 * negPart u p.2 * c₀ := mul_comm _ _
          _ ≤ posPart u p.1 * negPart u p.2 * (‖p.1 - p.2‖ ^ Module.finrank ℝ E)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv hnn
    _ ≤ ∫ p : E × E, posPart u p.1 * negPart u p.2 * (‖p.1 - p.2‖ ^ Module.finrank ℝ E)⁻¹ := by
        refine setIntegral_le_integral (integrable_posNeg_kernel u) ?_
        rw [Measure.volume_eq_prod E E]
        filter_upwards [QuasiMeasurePreserving.ae_eq_comp
          (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
            (ν := (volume : Measure E))) (coeFn_posPart u),
          QuasiMeasurePreserving.ae_eq_comp
          (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
            (ν := (volume : Measure E))) (coeFn_negPart u)]
          with p h1 h2
        dsimp at h1 h2 ⊢; rw [h1, h2]; positivity

/-- **Geodesic convexity of $\mathcal{E}_L$**: for $\sigma_t = \sqrt{t u^2 + (1-t) v^2}$ with
$t \in [0, 1]$, $\mathcal{E}_L(\sigma_t, \sigma_t) \le t\,\mathcal{E}_L(u, u) +
(1 - t)\,\mathcal{E}_L(v, v)$. -/
theorem logDirichletForm_geodesicComb_le [Nontrivial E] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (u v : LogDirichletSpace E Ω hΩ) :
    logDirichletForm (geodesicComb ht0 ht1 u v) (geodesicComb ht0 ht1 u v) ≤
      t * logDirichletForm u u + (1 - t) * logDirichletForm v v := by
  let σ := geodesicComb ht0 ht1 u v
  have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hcd : 0 < logLaplacianConst (Module.finrank ℝ E) := logLaplacianConst_pos finrank_pos
  have hnear :
      nearBilinearForm σ σ ≤ t * nearBilinearForm u u + (1 - t) * nearBilinearForm v v := by
    rw [nearBilinearForm_def, nearBilinearForm_def, nearBilinearForm_def]
    have hrhs : t * (logLaplacianConst (Module.finrank ℝ E) / 2 *
          ∫ p : E × E, (u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2)) +
        (1 - t) * (logLaplacianConst (Module.finrank ℝ E) / 2 *
          ∫ p : E × E, (v p.1 - v p.2) * (v p.1 - v p.2) * logNearKernel E (p.1 - p.2)) =
        logLaplacianConst (Module.finrank ℝ E) / 2 *
          ∫ p : E × E, (t * ((u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2)) +
            (1 - t) * ((v p.1 - v p.2) * (v p.1 - v p.2) * logNearKernel E (p.1 - p.2))) := by
      rw [integral_add ((integrable_nearField_diff_mul u u).const_mul t)
        ((integrable_nearField_diff_mul v v).const_mul (1 - t)),
        integral_const_mul, integral_const_mul]; ring
    rw [hrhs]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_nearField_diff_mul σ σ)
      (((integrable_nearField_diff_mul u u).const_mul t).add
        ((integrable_nearField_diff_mul v v).const_mul (1 - t))) ?_) (by positivity)
    rw [Measure.volume_eq_prod E E]
    filter_upwards [QuasiMeasurePreserving.ae_eq_comp
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
      (coeFn_geodesicComb ht0 ht1 u v),
      QuasiMeasurePreserving.ae_eq_comp
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
      (coeFn_geodesicComb ht0 ht1 u v)] with p h1 h2
    dsimp at h1 h2 ⊢; rw [h1, h2]
    have hd := ell2_comb_diff_sq_le ht0 ht1 (u p.1) (u p.2) (v p.1) (v p.2)
    simpa [sq, add_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hd (logNearKernel_nonneg (p.1 - p.2))
  have hfar : t * farBilinearForm u u + (1 - t) * farBilinearForm v v ≤ farBilinearForm σ σ := by
    rw [farBilinearForm_def, farBilinearForm_def, farBilinearForm_def]
    have hlhs : t * (logLaplacianConst (Module.finrank ℝ E) *
          ∫ p : E × E, u p.1 * u p.2 * logFarKernel E (p.1 - p.2)) +
        (1 - t) * (logLaplacianConst (Module.finrank ℝ E) *
          ∫ p : E × E, v p.1 * v p.2 * logFarKernel E (p.1 - p.2)) =
        logLaplacianConst (Module.finrank ℝ E) *
          ∫ p : E × E, (t * (u p.1 * u p.2 * logFarKernel E (p.1 - p.2)) +
            (1 - t) * (v p.1 * v p.2 * logFarKernel E (p.1 - p.2))) := by
      rw [integral_add ((integrable_farField_mul u u).const_mul t)
        ((integrable_farField_mul v v).const_mul (1 - t)),
        integral_const_mul, integral_const_mul]; ring
    rw [hlhs]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae
      (((integrable_farField_mul u u).const_mul t).add
        ((integrable_farField_mul v v).const_mul (1 - t)))
      (integrable_farField_mul σ σ) ?_) hcd.le
    rw [Measure.volume_eq_prod E E]
    filter_upwards [QuasiMeasurePreserving.ae_eq_comp
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
      (coeFn_geodesicComb ht0 ht1 u v),
      QuasiMeasurePreserving.ae_eq_comp
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
      (coeFn_geodesicComb ht0 ht1 u v)] with p h1 h2
    dsimp at h1 h2 ⊢; rw [h1, h2]
    have hcs := ell2_comb_sq_sub_le ht0 ht1 (u p.1) (u p.2) (v p.1) (v p.2)
    simpa [add_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hcs (logFarKernel_nonneg (p.1 - p.2))
  have hL2 : ⟪σ.toLp, σ.toLp⟫_ℝ = t * ⟪u.toLp, u.toLp⟫_ℝ + (1 - t) * ⟪v.toLp, v.toLp⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((L2.integrable_inner (𝕜 := ℝ) u.toLp u.toLp).const_mul t)
        ((L2.integrable_inner (𝕜 := ℝ) v.toLp v.toLp).const_mul (1 - t))]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_geodesicComb ht0 ht1 u v] with x hx
    simp only [RCLike.inner_apply, conj_trivial]
    rw [← coe_apply, hx, ← sq, Real.sq_sqrt (by positivity)]; simp [coe_apply, sq]
  rw [logDirichletForm_def, logDirichletForm_def, logDirichletForm_def, hL2]
  linarith

end BilinearForm

/-! ### 2. Logarithmic Orlicz Modular Bound and Small-Support Concentration -/

section OrliczModular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

omit [Nontrivial E] in
private lemma integral_logNearKernel_half_annulus_ge' (K : ℕ) :
    (K : ℝ) * volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2)) ≤
      ∫ z in ball (0 : E) (1 / 2) \ ball (0 : E) ((1 / 2 : ℝ) ^ (K + 1)),
        logNearKernel E z := by
  induction K with
  | zero => simp
  | succ K ih =>
    let A := ball (0 : E) (1 / 2) \ ball (0 : E) ((1 / 2 : ℝ) ^ (K + 1))
    let B := ball (0 : E) ((1 / 2 : ℝ) ^ (K + 1)) \ ball (0 : E) ((1 / 2 : ℝ) ^ (K + 2))
    have hAB : ball (0 : E) (1 / 2) \ ball (0 : E) ((1 / 2 : ℝ) ^ (K + 2)) = A ∪ B := by
      ext z; simp only [A, B, Set.mem_sdiff, mem_union, mem_ball_zero_iff, not_lt]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
      · by_cases hK : (1 / 2 : ℝ) ^ (K + 1) ≤ ‖z‖
        · exact Or.inl ⟨h1, hK⟩
        · exact Or.inr ⟨lt_of_not_ge hK, h2⟩
      · rintro (⟨h1, hK⟩ | ⟨hK, h2⟩)
        · exact ⟨h1, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)).trans hK⟩
        · refine ⟨hK.trans_le ?_, h2⟩
          simpa using pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            (Nat.succ_pos K)
    have hdisj : Disjoint A B := disjoint_left.mpr fun _ hzA hzB ↦ hzA.2 hzB.1
    have hmB : MeasurableSet B := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
    rw [hAB, setIntegral_union hdisj hmB (integrableOn_logNearKernel_annulus (by positivity))
      (integrableOn_logNearKernel_shell (K + 1))]
    have hB := integral_logNearKernel_shell_ge (E := E) (K + 1)
    push_cast; linarith

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : (1 / 4 : ℝ) ≤ (Real.exp 1)⁻¹ := by
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ Real.exp (-1 / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      _ = Real.exp (-1) := by rw [sq, ← Real.exp_add]; norm_num
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul := mul_le_mul_of_nonneg_right h2 hexp.le
  rw [inv_mul_cancel₀ hexp.ne'] at hmul
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact (Real.log_le_log two_pos h2).trans_eq (Real.log_exp 1)

/-- **Logarithmic Orlicz modular bound on the unit ball of $\mathbb{H}(\Omega)$**
(Arora–Giacomoni–Vaishnavi *Fract. Calc. Appl. Anal.* 2025; Chen–Weth *Comm. Partial Differential
Equations* 44 (2019)): on any bounded domain $\Omega \subseteq E$ (`[Nontrivial E]`), there exists
$C > 0$ such that for every $u \in \mathbb{H}(\Omega)$ with $\|u\| \le 1$, the function
$x \mapsto (u(x))^2 \ln(e + |u(x)|)$ is Lebesgue integrable on $E$ and satisfies
$$\int_E (u(x))^2 \ln\bigl(e + |u(x)|\bigr)\,dx \le C.$$ -/
theorem exists_integral_sq_mul_log_le (hΩ : Bornology.IsBounded Ω) :
    ∃ C > 0, ∀ u : LogDirichletSpace E Ω hΩ, ‖u‖ ≤ 1 →
      Integrable (fun x : E ↦ (u x) ^ 2 * Real.log (Real.exp 1 + |u x|)) volume ∧
      (∫ x : E, (u x) ^ 2 * Real.log (Real.exp 1 + |u x|)) ≤ C := by
  let d := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := finrank_pos
  have hc_shell : 0 < volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2)) := volume_unitShell_pos
  have hcd_pos : 0 < logLaplacianConst d := logLaplacianConst_pos hd_pos
  let c_s : ℝ := volume.real (ball (0 : E) 1 \ ball (0 : E) (1 / 2))
  let C_P : ℝ := max (‖toL2CLM E Ω hΩ‖ ^ 2) 1
  have hCP_pos : 0 < C_P := lt_of_lt_of_le one_pos (le_max_right _ _)
  let V₁ : ℝ := volume.real (ball (0 : E) 1)
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let B₀ : ℝ := 4 * (2 : ℝ) ^ (2 * d) * V₁ * C_P / c_s ^ 2
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt B₀
  let m₀ : ℕ := max (2 * d) (m₁ + 1)
  have hm₀_2d : 2 * d ≤ m₀ := le_max_left _ _
  have hm₀_pow : B₀ ≤ (2 : ℝ) ^ m₀ := by
    have h1 : B₀ ≤ (m₀ : ℝ) :=
      hm₁.le.trans (by exact_mod_cast (Nat.le_succ m₁).trans (le_max_right _ _))
    exact h1.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  let L₀ : ℝ := Real.log (Real.exp 1 + (2 : ℝ) ^ m₀)
  have hL₀_pos : 0 < L₀ := Real.log_pos <| by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) m₀]
  let C_tot : ℝ := L₀ * C_P + (24 * (d : ℝ) / c_s) * (2 / logLaplacianConst d) + 1
  refine ⟨C_tot, by dsimp [C_tot]; positivity, fun u hu_norm ↦ ?_⟩
  let w : E → ℝ := fun x ↦ |u x|
  have hw_L2 : ‖u.toLp‖ ^ 2 ≤ C_P := by
    have hop : ‖u.toLp‖ ≤ ‖toL2CLM E Ω hΩ‖ * ‖u‖ := by
      simpa [toL2CLM_apply] using (toL2CLM E Ω hΩ).le_opNorm u
    have hle : ‖u.toLp‖ ≤ ‖toL2CLM E Ω hΩ‖ :=
      hop.trans ((mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)).trans_eq (mul_one _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (le_max_left _ _)
  have hw_energy : eLogEnergy E w ≤ ENNReal.ofReal (2 / logLaplacianConst d) := by
    have hle : eLogEnergy E w ≤ eLogEnergy E u := by
      rw [eLogEnergy_def, eLogEnergy_def]
      refine lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal ?_
      have habs := abs_abs_sub_abs_le (u p.1) (u p.2)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, sq_abs] at hsq
      exact mul_le_mul_of_nonneg_right hsq (logNearKernel_nonneg _)
    have heq : eLogEnergy E u = ENNReal.ofReal (2 / logLaplacianConst d * ‖u‖ ^ 2) := by
      rw [← ENNReal.ofReal_toReal u.eLogEnergy_lt_top.ne]
      congr 1
      rw [norm_sq_eq, nearBilinearForm_self_eq_toReal]
      dsimp [d] at hcd_pos ⊢
      field_simp [hcd_pos.ne']
    refine hle.trans (heq.le.trans (ENNReal.ofReal_le_ofReal ?_))
    have hsq1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    nlinarith [div_pos two_pos hcd_pos]
  -- Key pointwise bound for every `x : E`.
  have hpw : ∀ x : E,
      ENNReal.ofReal ((u x) ^ 2 * Real.log (Real.exp 1 + |u x|)) ≤
        ENNReal.ofReal L₀ * ENNReal.ofReal ((u x) ^ 2) +
          ENNReal.ofReal (24 * (d : ℝ) / c_s) *
            ∫⁻ z : E, ENNReal.ofReal (logNearKernel E z * (w x - w (x - z)) ^ 2) := fun x ↦ by
    by_cases hsmall : w x < (2 : ℝ) ^ m₀
    · have hlog : Real.log (Real.exp 1 + |u x|) ≤ L₀ :=
        Real.log_le_log (by positivity) (by dsimp [w] at hsmall; linarith)
      have h1 : (u x) ^ 2 * Real.log (Real.exp 1 + |u x|) ≤ L₀ * (u x) ^ 2 := by
        nlinarith [sq_nonneg (u x)]
      exact (ENNReal.ofReal_le_ofReal h1).trans <|
        (ENNReal.ofReal_mul hL₀_pos.le).trans_le le_self_add
    · push Not at hsmall
      have hex : ∃ k : ℕ, w x < (2 : ℝ) ^ (k + 1) := by
        obtain ⟨N, hN⟩ := exists_nat_gt (w x)
        have h1 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
        have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
        exact ⟨N, hN.trans_le (h1.trans h2)⟩
      classical
      let m : ℕ := Nat.find hex
      have hm_up : w x < (2 : ℝ) ^ (m + 1) := Nat.find_spec hex
      have hm_ge_m₀ : m₀ ≤ m := by
        by_contra hlt
        push Not at hlt
        have hle_pow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ m₀ :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
        linarith
      have hm_pos : 0 < m := lt_of_lt_of_le (by omega) hm_ge_m₀
      obtain ⟨m', hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hm_low : (2 : ℝ) ^ m ≤ w x := by
        have hlt : m' < m := hm_eq ▸ Nat.lt_succ_self m'
        have hmin := Nat.find_min hex hlt
        push Not at hmin
        simpa [hm_eq] using hmin
      let m₁_val : ℕ := m
      let K : ℕ := m₁_val / (2 * d)
      have hK_pos : 1 ≤ K := Nat.div_pos (hm₀_2d.trans hm_ge_m₀) (by omega)
      have hKd_le : 2 * d * K ≤ m₁_val := Nat.mul_div_le m₁_val (2 * d)
      have hm_lt_Kd : m₁_val < 2 * d * (K + 1) := Nat.lt_mul_div_succ m₁_val (by omega)
      let A_K : Set E := ball (0 : E) (1 / 2) \ ball (0 : E) ((1 / 2 : ℝ) ^ (K + 1))
      have hmAK : MeasurableSet A_K := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
      have hAK_fin : volume A_K < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
      let M_K : ℝ := ∫ z in A_K, logNearKernel E z
      have hMK_ge : (K : ℝ) * c_s ≤ M_K := integral_logNearKernel_half_annulus_ge' K
      have hMK_ge_cs : c_s ≤ M_K := by
        have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK_pos
        nlinarith
      have hMK_pos : 0 < M_K := lt_of_lt_of_le hc_shell hMK_ge_cs
      let B_K : ℝ := (2 : ℝ) ^ ((K + 1) * d)
      have hk_le_BK : ∀ z ∈ A_K, logNearKernel E z ≤ B_K := fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := (mem_ball_zero_iff.mp hz.1).trans (by norm_num)
        have hlow : (1 / 2 : ℝ) ^ (K + 1) ≤ ‖z‖ := not_lt.mp (mem_ball_zero_iff.not.mp hz.2)
        have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hlow
        rw [logNearKernel_def]; simp only [show 0 < Module.finrank ℝ E from hd_pos, hz_pos, hz1,
          and_self, ↓reduceIte]
        calc (‖z‖ ^ d)⁻¹ ≤ (((1 / 2 : ℝ) ^ (K + 1)) ^ d)⁻¹ :=
              inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlow d)
          _ = B_K := by dsimp [B_K]; rw [← pow_mul, one_div, inv_pow, inv_inv]
      -- Bound `(∫ z in A_K, k z * w (x - z)) ^ 2 ≤ B_K ^ 2 * V₁ * C_P`.
      have hw_shift : MemLp (fun z : E ↦ w (x - z)) 2 volume :=
        ((Lp.memLp u.toLp).abs).comp_measurePreserving
          (Measure.measurePreserving_sub_left volume x)
      have hk_L2 : MemLp (A_K.indicator (logNearKernel E)) 2 volume := by
        have hdom : MemLp ((ball (0 : E) 1).indicator fun _ : E ↦ B_K) 2 volume :=
          memLp_indicator_const 2 isOpen_ball.measurableSet.nullMeasurableSet B_K
            (Or.inr measure_ball_lt_top.ne)
        refine hdom.mono' (measurable_logNearKernel.indicator hmAK).aestronglyMeasurable
          (.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ A_K
        · have hzB1 : z ∈ ball (0 : E) 1 :=
            mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz.1).trans (by norm_num))
          simpa [hz, hzB1, Real.norm_of_nonneg (logNearKernel_nonneg z)] using hk_le_BK z hz
        · by_cases hzB1 : z ∈ ball (0 : E) 1 <;> simp [hz, hzB1, B_K]
      have hint_kw : IntegrableOn (fun z : E ↦ logNearKernel E z * w (x - z)) A_K volume := by
        refine (integrable_indicator_iff hmAK).mp ?_
        refine (hk_L2.integrable_mul hw_shift).congr (.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ A_K <;> simp [hz]
      have hcs1 : (∫ z in A_K, logNearKernel E z * w (x - z)) ^ 2 ≤ B_K ^ 2 * V₁ * C_P := by
        have heq_in : (∫ z in A_K, logNearKernel E z * w (x - z)) =
            ⟪hk_L2.toLp _, hw_shift.toLp _⟫_ℝ := by
          rw [← integral_indicator hmAK, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hk_L2.coeFn_toLp, hw_shift.coeFn_toLp] with z h1 h2
          simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2]
          by_cases hz : z ∈ A_K <;> simp [hz, mul_comm]
        have hn_k : ‖hk_L2.toLp _‖ ^ 2 ≤ B_K ^ 2 * V₁ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hc : (∫ z : E, ⟪(hk_L2.toLp _ : E → ℝ) z, (hk_L2.toLp _ : E → ℝ) z⟫_ℝ) =
              ∫ z in A_K, (logNearKernel E z) ^ 2 := by
            rw [← integral_indicator hmAK]; refine integral_congr_ae ?_
            filter_upwards [hk_L2.coeFn_toLp] with z hz
            simp only [RCLike.inner_apply, conj_trivial]; rw [hz]
            by_cases hm : z ∈ A_K <;> simp [hm, sq]
          rw [hc]
          have hsub1 : A_K ⊆ ball (0 : E) 1 :=
            sdiff_subset.trans (ball_subset_ball (by norm_num))
          calc ∫ z in A_K, (logNearKernel E z) ^ 2
              ≤ ∫ _ in A_K, B_K ^ 2 := by
                refine setIntegral_mono_on ?_ (integrableOn_const hAK_fin.ne) hmAK fun z hz ↦
                  pow_le_pow_left₀ (logNearKernel_nonneg z) (hk_le_BK z hz) 2
                refine (integrable_indicator_iff hmAK).mp ?_
                exact hk_L2.integrable_sq.congr
                  (.of_forall fun z ↦ by by_cases hm : z ∈ A_K <;> simp [hm])
            _ = volume.real A_K * B_K ^ 2 := by rw [setIntegral_const, smul_eq_mul]
            _ ≤ B_K ^ 2 * V₁ := by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left (measureReal_mono hsub1 measure_ball_lt_top.ne)
                  (sq_nonneg _)
        have hn_w : ‖hw_shift.toLp _‖ ^ 2 ≤ C_P := by
          have heq_w : ‖hw_shift.toLp _‖ ^ 2 = ‖u.toLp‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
              L2.inner_def, L2.inner_def]
            have h1 : (∫ z : E, ⟪(hw_shift.toLp _ : E → ℝ) z, (hw_shift.toLp _ : E → ℝ) z⟫_ℝ) =
                ∫ z : E, (u (x - z)) ^ 2 := by
              refine integral_congr_ae ?_
              filter_upwards [hw_shift.coeFn_toLp] with z hz
              simp only [RCLike.inner_apply, conj_trivial]; rw [hz]
              change w (x - z) * w (x - z) = _
              dsimp [w]; rw [← sq, sq_abs]
            have h2 : (∫ z : E, ⟪(u.toLp : E → ℝ) z, (u.toLp : E → ℝ) z⟫_ℝ) =
                ∫ z : E, (u z) ^ 2 :=
              integral_congr_ae (.of_forall fun _ ↦ by simp [coe_apply, sq])
            rw [h1, h2]
            exact integral_sub_left_eq_self (fun y : E ↦ (u y) ^ 2) volume x
          exact heq_w.trans_le hw_L2
        have habs := abs_real_inner_le_norm (hk_L2.toLp _) (hw_shift.toLp _)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs, mul_pow, ← heq_in] at hsq
        have hBK_sq_V1_nn : 0 ≤ B_K ^ 2 * V₁ := by positivity
        exact hsq.trans ((mul_le_mul hn_k hn_w (sq_nonneg _) hBK_sq_V1_nn).trans_eq (by ring))
      -- Bound `(∫ z in A_K, k z * (w x - w (x - z))) ^ 2 ≤ M_K * ...`.
      let μA : Measure E := volume.restrict A_K
      have hf₁ : MemLp (fun z : E ↦ Real.sqrt (logNearKernel E z)) 2 μA := by
        have hdom : MemLp (fun _ : E ↦ Real.sqrt B_K) 2 μA := by
          have : IsFiniteMeasure μA := ⟨by simpa [μA] using hAK_fin⟩
          exact memLp_const _
        refine hdom.mono'
          (Real.continuous_sqrt.measurable.comp measurable_logNearKernel).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hmAK] with z hz
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hk_le_BK z hz)
      have hf₂ : MemLp (fun z : E ↦ Real.sqrt (logNearKernel E z) * (w x - w (x - z))) 2 μA := by
        have hp1 : MemLp (fun z : E ↦ w x * Real.sqrt (logNearKernel E z)) 2 μA :=
          hf₁.const_mul (w x)
        have hp2 : MemLp (fun z : E ↦ Real.sqrt (logNearKernel E z) * w (x - z)) 2 μA := by
          refine ((hw_shift.restrict A_K).abs.const_mul (Real.sqrt B_K)).mono'
            (hf₁.aestronglyMeasurable.mul (hw_shift.restrict A_K).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem hmAK] with z hz
          change |Real.sqrt (logNearKernel E z) * w (x - z)| ≤ Real.sqrt B_K * |w (x - z)|
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hk_le_BK z hz)) (abs_nonneg _)
        have heq_f₂ : (fun z : E ↦ Real.sqrt (logNearKernel E z) * (w x - w (x - z))) =
            (fun z : E ↦ w x * Real.sqrt (logNearKernel E z)) -
              (fun z : E ↦ Real.sqrt (logNearKernel E z) * w (x - z)) := by
          ext z; dsimp; ring
        rw [heq_f₂]
        exact hp1.sub hp2
      have hcs2 : (∫ z in A_K, logNearKernel E z * (w x - w (x - z))) ^ 2 ≤
          M_K * ∫ z in A_K, logNearKernel E z * (w x - w (x - z)) ^ 2 := by
        have heq_in : (∫ z in A_K, logNearKernel E z * (w x - w (x - z))) =
            ⟪hf₁.toLp _, hf₂.toLp _⟫_ℝ := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hf₁.coeFn_toLp, hf₂.coeFn_toLp] with z h1 h2
          simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2]
          ring_nf; rw [Real.sq_sqrt (logNearKernel_nonneg z)]; ring
        have hn1 : ‖hf₁.toLp _‖ ^ 2 = M_K := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hf₁.coeFn_toLp] with z hz
          simp only [RCLike.inner_apply, conj_trivial]; rw [hz]
          change Real.sqrt (logNearKernel E z) * Real.sqrt (logNearKernel E z) = _
          rw [← sq, Real.sq_sqrt (logNearKernel_nonneg z)]
        have hn2 : ‖hf₂.toLp _‖ ^ 2 =
            ∫ z in A_K, logNearKernel E z * (w x - w (x - z)) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hf₂.coeFn_toLp] with z hz
          simp only [RCLike.inner_apply, conj_trivial]; rw [hz]
          rw [show (Real.sqrt (logNearKernel E z) * (w x - w (x - z))) *
              (Real.sqrt (logNearKernel E z) * (w x - w (x - z))) =
              Real.sqrt (logNearKernel E z) ^ 2 * (w x - w (x - z)) ^ 2 by ring,
            Real.sq_sqrt (logNearKernel_nonneg z)]
        rw [heq_in, ← hn1, ← hn2, ← mul_pow]
        have habs := abs_real_inner_le_norm (hf₁.toLp _) (hf₂.toLp _)
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hdecomp : M_K * w x =
          (∫ z in A_K, logNearKernel E z * w (x - z)) +
            ∫ z in A_K, logNearKernel E z * (w x - w (x - z)) := by
        have hint1 : IntegrableOn (fun z : E ↦ logNearKernel E z * w x) A_K volume :=
          (integrableOn_logNearKernel_annulus (by positivity)).mul_const (w x)
        have hsub := integral_sub hint1 hint_kw
        simp_rw [← mul_sub] at hsub
        have hmul_c : ∫ z in A_K, logNearKernel E z * w x = M_K * w x := integral_mul_const _ _
        linarith
      have hMK_sq_wx : M_K ^ 2 * (w x) ^ 2 ≤
          2 * (B_K ^ 2 * V₁ * C_P) +
            2 * (M_K * ∫ z in A_K, logNearKernel E z * (w x - w (x - z)) ^ 2) := by
        have hsq : (M_K * w x) ^ 2 ≤
            2 * (∫ z in A_K, logNearKernel E z * w (x - z)) ^ 2 +
              2 * (∫ z in A_K, logNearKernel E z * (w x - w (x - z))) ^ 2 := by
          rw [hdecomp]
          nlinarith [sq_nonneg ((∫ z in A_K, logNearKernel E z * w (x - z)) -
            ∫ z in A_K, logNearKernel E z * (w x - w (x - z)))]
        linarith
      have habsorb : 2 * (B_K ^ 2 * V₁ * C_P) ≤ (1 / 2 : ℝ) * M_K ^ 2 * (w x) ^ 2 := by
        have hBK_sq : B_K ^ 2 = (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (2 * d * K) := by
          dsimp [B_K]
          rw [← pow_mul, show (K + 1) * d * 2 = 2 * d + 2 * d * K by ring, pow_add]
        have hpow_le : (2 : ℝ) ^ m₀ * (2 : ℝ) ^ (2 * d * K) ≤ (w x) ^ 2 := by
          rw [← pow_add]
          exact (pow_le_pow_right₀ (by norm_num) (by omega : m₀ + 2 * d * K ≤ 2 * m₁_val)).trans
            ((by rw [mul_comm 2 m₁_val, pow_mul] : (2 : ℝ) ^ (2 * m₁_val) =
              ((2 : ℝ) ^ m₁_val) ^ 2).le.trans (pow_le_pow_left₀ (by positivity) hm_low 2))
        have hcs_sq : c_s ^ 2 ≤ M_K ^ 2 := pow_le_pow_left₀ hc_shell.le hMK_ge_cs 2
        have hcs_ne : c_s ≠ 0 := hc_shell.ne'
        calc 2 * (B_K ^ 2 * V₁ * C_P)
            = (1 / 2 : ℝ) * c_s ^ 2 * B₀ * (2 : ℝ) ^ (2 * d * K) := by
              rw [hBK_sq]; dsimp [B₀]; field_simp [hcs_ne]; ring
          _ ≤ (1 / 2 : ℝ) * c_s ^ 2 * (2 : ℝ) ^ m₀ * (2 : ℝ) ^ (2 * d * K) := by gcongr
          _ ≤ (1 / 2 : ℝ) * M_K ^ 2 * (w x) ^ 2 := by
              rw [mul_assoc ((1 / 2 : ℝ) * c_s ^ 2)]; gcongr
      have hMK_wx : M_K * (w x) ^ 2 ≤
          4 * ∫ z in A_K, logNearKernel E z * (w x - w (x - z)) ^ 2 := by
        have h1 : (1 / 2 : ℝ) * M_K ^ 2 * (w x) ^ 2 ≤
            2 * (M_K * ∫ z in A_K, logNearKernel E z * (w x - w (x - z)) ^ 2) := by linarith
        have h2 : M_K * (M_K * (w x) ^ 2) ≤
            M_K * (4 * ∫ z in A_K, logNearKernel E z * (w x - w (x - z)) ^ 2) := by linarith
        exact le_of_mul_le_mul_left h2 hMK_pos
      have hlog_le : Real.log (Real.exp 1 + |u x|) ≤ (6 * (d : ℝ) / c_s) * M_K := by
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (m₁_val + 1) :=
          (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).le.trans
            (pow_le_pow_right₀ (by norm_num) (by omega))
        have hsum_le : Real.exp 1 + |u x| ≤ (2 : ℝ) ^ (m₁_val + 2) := by
          have := exp_one_le_four
          rw [pow_succ]; linarith [hm_up]
        have hm_6dK : (m₁_val + 2 : ℝ) ≤ 6 * (d : ℝ) * (K : ℝ) := by
          have h1 : m₁_val < 2 * d * K + 2 * d := by simpa [Nat.mul_add] using hm_lt_Kd
          have h2 : 2 * d ≤ 2 * d * K := Nat.le_mul_of_pos_right _ hK_pos
          have h3 : 6 * d * K = 3 * (2 * d * K) := by ring
          exact_mod_cast (by omega : m₁_val + 2 ≤ 6 * d * K)
        have hcs_ne : c_s ≠ 0 := hc_shell.ne'
        calc Real.log (Real.exp 1 + |u x|)
            ≤ Real.log ((2 : ℝ) ^ (m₁_val + 2)) := Real.log_le_log (by positivity) hsum_le
          _ = ((m₁_val + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (m₁_val + 2)
          _ ≤ ((m₁_val + 2 : ℕ) : ℝ) * 1 := by gcongr; exact log_two_le_one
          _ ≤ 6 * (d : ℝ) * (K : ℝ) := by push_cast; linarith
          _ = (6 * (d : ℝ) / c_s) * ((K : ℝ) * c_s) := by field_simp [hcs_ne]
          _ ≤ (6 * (d : ℝ) / c_s) * M_K := mul_le_mul_of_nonneg_left hMK_ge (by positivity)
      have hreal_bound : (u x) ^ 2 * Real.log (Real.exp 1 + |u x|) ≤
          (24 * (d : ℝ) / c_s) * ∫ z in A_K, logNearKernel E z * (w x - w (x - z)) ^ 2 := by
        rw [← sq_abs (u x)]
        calc (w x) ^ 2 * Real.log (Real.exp 1 + |u x|)
            ≤ (w x) ^ 2 * ((6 * (d : ℝ) / c_s) * M_K) := by gcongr
          _ = (6 * (d : ℝ) / c_s) * (M_K * (w x) ^ 2) := by ring
          _ ≤ (6 * (d : ℝ) / c_s) *
                (4 * ∫ z in A_K, logNearKernel E z * (w x - w (x - z)) ^ 2) := by gcongr
          _ = (24 * (d : ℝ) / c_s) *
                ∫ z in A_K, logNearKernel E z * (w x - w (x - z)) ^ 2 := by ring
      calc ENNReal.ofReal ((u x) ^ 2 * Real.log (Real.exp 1 + |u x|))
          ≤ ENNReal.ofReal (24 * (d : ℝ) / c_s) *
              ENNReal.ofReal (∫ z in A_K, logNearKernel E z * (w x - w (x - z)) ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal hreal_bound
        _ ≤ ENNReal.ofReal (24 * (d : ℝ) / c_s) *
              ∫⁻ z in A_K, ENNReal.ofReal (logNearKernel E z * (w x - w (x - z)) ^ 2) := by
            gcongr
            rw [← Real.eNorm_eq_ofReal
              (integral_nonneg fun z ↦ mul_nonneg (logNearKernel_nonneg z) (sq_nonneg _))]
            refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)
            rw [Real.eNorm_eq_ofReal (mul_nonneg (logNearKernel_nonneg z) (sq_nonneg _))]
        _ ≤ ENNReal.ofReal (24 * (d : ℝ) / c_s) *
              ∫⁻ z : E, ENNReal.ofReal (logNearKernel E z * (w x - w (x - z)) ^ 2) := by
            gcongr; exact Measure.restrict_le_self
        _ ≤ _ := le_add_self
  -- Integrate `hpw` over `x : E`.
  have hm_sq : AEMeasurable (fun x : E ↦ ENNReal.ofReal ((u x) ^ 2)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((aemeasurable_coe u).pow_const 2)
  have hm_prod : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal
      (logNearKernel E p.2 * (w p.1 - w (p.1 - p.2)) ^ 2))
      ((volume : Measure E).prod (volume : Measure E)) := by
    have hw_ae : AEMeasurable w volume :=
      continuous_abs.measurable.comp_aemeasurable (aemeasurable_coe u)
    have h1 := hw_ae.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    have h2 := hw_ae.comp_quasiMeasurePreserving
      (MeasureTheory.quasiMeasurePreserving_sub (μ := (volume : Measure E))
        (ν := (volume : Measure E)))
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((measurable_logNearKernel.comp measurable_snd).aemeasurable.mul ((h1.sub h2).pow_const 2))
  have hlin_tot : (∫⁻ x : E, ENNReal.ofReal ((u x) ^ 2 * Real.log (Real.exp 1 + |u x|))) ≤
      ENNReal.ofReal C_tot := by
    calc ∫⁻ x : E, ENNReal.ofReal ((u x) ^ 2 * Real.log (Real.exp 1 + |u x|))
        ≤ ∫⁻ x : E, (ENNReal.ofReal L₀ * ENNReal.ofReal ((u x) ^ 2) +
            ENNReal.ofReal (24 * (d : ℝ) / c_s) *
              ∫⁻ z : E, ENNReal.ofReal (logNearKernel E z * (w x - w (x - z)) ^ 2)) :=
          lintegral_mono hpw
      _ = ENNReal.ofReal L₀ * (∫⁻ x : E, ENNReal.ofReal ((u x) ^ 2)) +
            ENNReal.ofReal (24 * (d : ℝ) / c_s) *
              ∫⁻ x : E, ∫⁻ z : E, ENNReal.ofReal (logNearKernel E z * (w x - w (x - z)) ^ 2) := by
          rw [lintegral_add_left' (hm_sq.const_mul _),
            lintegral_const_mul'' _ hm_sq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal L₀ * ENNReal.ofReal (‖u.toLp‖ ^ 2) +
            ENNReal.ofReal (24 * (d : ℝ) / c_s) * eLogEnergy E w := by
          congr 2
          · have hint_u : Integrable (fun x : E ↦ (u x) ^ 2) volume := by
              simpa [sq] using L2.integrable_inner (𝕜 := ℝ) u.toLp u.toLp
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            have heq : (∫ x : E, ⟪(u.toLp : E → ℝ) x, (u.toLp : E → ℝ) x⟫_ℝ) =
                ∫ x : E, (u x) ^ 2 :=
              integral_congr_ae (.of_forall fun _ ↦ by simp [coe_apply, sq])
            rw [heq, ofReal_integral_eq_lintegral_ofReal hint_u (.of_forall fun _ ↦ sq_nonneg _)]
          · have hw_ae : AEMeasurable w volume :=
              continuous_abs.measurable.comp_aemeasurable (aemeasurable_coe u)
            rw [lintegral_lintegral_swap hm_prod, eLogEnergy_eq_lintegral_shift (f := w) hw_ae]
            refine lintegral_congr fun z ↦ ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_congr fun _ ↦ ENNReal.ofReal_mul (logNearKernel_nonneg z)
      _ ≤ ENNReal.ofReal L₀ * ENNReal.ofReal C_P +
            ENNReal.ofReal (24 * (d : ℝ) / c_s) * ENNReal.ofReal (2 / logLaplacianConst d) := by
          gcongr
      _ ≤ ENNReal.ofReal C_tot := by
          rw [← ENNReal.ofReal_mul hL₀_pos.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by dsimp [C_tot]; linarith)
  have hnn : ∀ x : E, 0 ≤ (u x) ^ 2 * Real.log (Real.exp 1 + |u x|) := fun x ↦ by
    have hgt : 1 ≤ Real.exp 1 + |u x| := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      linarith [abs_nonneg (u x)]
    exact mul_nonneg (sq_nonneg _) (Real.log_nonneg hgt)
  have hmeas_f : AEStronglyMeasurable
      (fun x : E ↦ (u x) ^ 2 * Real.log (Real.exp 1 + |u x|)) volume :=
    (((aemeasurable_coe u).pow_const 2).mul
      (Real.measurable_log.comp_aemeasurable
        (aemeasurable_const.add (continuous_abs.measurable.comp_aemeasurable
          (aemeasurable_coe u))))).aestronglyMeasurable
  have hint_f : Integrable (fun x : E ↦ (u x) ^ 2 * Real.log (Real.exp 1 + |u x|)) volume := by
    refine ⟨hmeas_f, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine (lintegral_mono fun x ↦ ?_).trans_lt (hlin_tot.trans_lt ENNReal.ofReal_lt_top)
    rw [Real.norm_of_nonneg (hnn x)]
  refine ⟨hint_f, ?_⟩
  have heq_int := ofReal_integral_eq_lintegral_ofReal hint_f (.of_forall hnn)
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (heq_int.trans_le hlin_tot)
  have hCtot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  rwa [ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.toReal_ofReal hCtot_pos.le] at hle

/-- **Small-support $L^2$ concentration estimate in $\mathbb{H}(\Omega)$**: there exists $C > 0$
depending only on $E$ and $\Omega$ such that whenever $u \in \mathbb{H}(\Omega)$ vanishes almost
everywhere outside a measurable set $S \subseteq E$ of finite measure and $M \ge 0$,
$$\|u\|_{L^2(E)}^2 \le
  \left(M^2 |S| + \frac{C}{\ln(e + M)}\right) \|u\|_{\mathbb{H}(\Omega)}^2.$$ -/
theorem exists_norm_toLp_sq_le_of_support (hΩ : Bornology.IsBounded Ω) :
    ∃ C > 0, ∀ (u : LogDirichletSpace E Ω hΩ) {S : Set E},
      MeasurableSet S → volume S < ⊤ →
      (∀ᵐ x ∂(volume : Measure E), x ∉ S → u x = 0) →
      ∀ {M : ℝ}, 0 ≤ M →
        ‖u.toLp‖ ^ 2 ≤ (M ^ 2 * volume.real S + C / Real.log (Real.exp 1 + M)) * ‖u‖ ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_integral_sq_mul_log_le hΩ
  refine ⟨C, hC_pos, fun u {S} hmS hS_fin huS {M} hM ↦ ?_⟩
  have hlogM_pos : 0 < Real.log (Real.exp 1 + M) := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact Real.log_pos (by linarith)
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hun_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let v : LogDirichletSpace E Ω hΩ := ‖u‖⁻¹ • u
    have hv_norm : ‖v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hun_pos.le),
        inv_mul_cancel₀ hun_pos.ne']
    obtain ⟨hint_v, hv_int⟩ := hC v hv_norm
    have hvS : ∀ᵐ x ∂(volume : Measure E), x ∉ S → v x = 0 := by
      filter_upwards [Lp.coeFn_smul ‖u‖⁻¹ u.toLp, huS] with x hsm hx hnot
      rw [coe_apply, toLp_smul, hsm, Pi.smul_apply, smul_eq_mul, ← coe_apply, hx hnot, mul_zero]
    have hint_v_sq : Integrable (fun x : E ↦ (v x) ^ 2) volume := by
      simpa [sq] using L2.integrable_inner (𝕜 := ℝ) v.toLp v.toLp
    have hint_ind : Integrable (S.indicator fun _ : E ↦ M ^ 2) volume :=
      memLp_one_iff_integrable.mp
        (memLp_indicator_const 1 hmS.nullMeasurableSet (M ^ 2) (Or.inr hS_fin.ne))
    have hv_L2_le : ‖v.toLp‖ ^ 2 ≤ M ^ 2 * volume.real S + C / Real.log (Real.exp 1 + M) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have heq : (∫ x : E, ⟪(v.toLp : E → ℝ) x, (v.toLp : E → ℝ) x⟫_ℝ) = ∫ x : E, (v x) ^ 2 :=
        integral_congr_ae (.of_forall fun _ ↦ by simp [coe_apply, sq])
      rw [heq]
      calc ∫ x : E, (v x) ^ 2
          ≤ ∫ x : E, (S.indicator (fun _ : E ↦ M ^ 2) x +
              ((v x) ^ 2 * Real.log (Real.exp 1 + |v x|)) / Real.log (Real.exp 1 + M)) := by
            refine integral_mono_ae hint_v_sq
              (hint_ind.add (hint_v.div_const _)) ?_
            filter_upwards [hvS] with x hx
            have hnn_log : 0 ≤ ((v x) ^ 2 * Real.log (Real.exp 1 + |v x|)) /
                Real.log (Real.exp 1 + M) := by
              have h1 : 1 ≤ Real.exp 1 + |v x| := by
                have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                linarith [abs_nonneg (v x)]
              exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_nonneg h1)) hlogM_pos.le
            by_cases hm : x ∈ S
            · rw [indicator_of_mem hm]
              by_cases hle : |v x| ≤ M
              · have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
                rw [sq_abs] at hsq; linarith
              · push Not at hle
                have hdiv : 1 ≤ Real.log (Real.exp 1 + |v x|) / Real.log (Real.exp 1 + M) :=
                  (one_le_div hlogM_pos).mpr (Real.log_le_log (by positivity) (by linarith))
                have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg (v x))
                rw [mul_one, ← mul_div_assoc] at hmul
                linarith [sq_nonneg M]
            · simp [hm, hx hm]
        _ = M ^ 2 * volume.real S +
              (∫ x : E, (v x) ^ 2 * Real.log (Real.exp 1 + |v x|)) /
                Real.log (Real.exp 1 + M) := by
            rw [integral_add hint_ind (hint_v.div_const _), integral_indicator hmS,
              setIntegral_const, smul_eq_mul, mul_comm (volume.real S), integral_div]
        _ ≤ M ^ 2 * volume.real S + C / Real.log (Real.exp 1 + M) := by
            gcongr
    have hv_norm_eq : ‖v.toLp‖ ^ 2 = ‖u‖⁻¹ ^ 2 * ‖u.toLp‖ ^ 2 := by
      rw [toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hun_pos.le), mul_pow]
    rw [hv_norm_eq] at hv_L2_le
    have hmul := mul_le_mul_of_nonneg_right hv_L2_le (sq_nonneg ‖u‖)
    have hcancel : ‖u‖⁻¹ ^ 2 * ‖u.toLp‖ ^ 2 * ‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 := by
      field_simp [hun_pos.ne']
    rwa [hcancel] at hmul

end OrliczModular

end LogDirichletSpace

end PaperLib.PDE
