/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.TorusLogSobolev.HolleyStroock

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Wirtinger Inequality, Bakry–Gentil–Ledoux 1D Torus LSI, Tensorization, and Sharpness Witnesses

This module establishes the sharp logarithmic Sobolev inequality on the flat $d$-dimensional
Euclidean quotient torus `Dynamics.EuclideanTorus d` with normalized Haar probability measure
`euclideanTorusHaar d`:

1. **Wirtinger's inequality on `Dynamics.EuclideanTorus 1`**: Parseval's identity and Fourier
   integration by parts on `(0, 1)` yield `wirtinger_euclideanTorus_one`,
   `variance_euclideanTorusHaar_one_le`, and the second-order bound
   `integral_norm_torusGrad_sq_le_laplacian_one`.
2. **Bakry–Gentil–Ledoux 1D torus LSI**: differentiating entropy `H(t)` and Fisher information
   `I(t)` along the periodic heat flow `euclideanTorusHeatSemigroup t` and applying Wirtinger's
   inequality to `√p_t` shows `t ↦ I(t) - 8 π² H(t)` is antitone on `(0, ∞)`, yielding
   `isTorusLogSobolev_euclideanTorusHaar_one` with sharp constant `1 / (8 * π ^ 2)` and the
   relative-entropy bound `klDiv_le_euclideanTorusHaar_one`.
3. **Tensorization and Holley–Stroock Gibbs corollary**: `MeasureTheory.Measure.entropy_pi_le` over
   `UnitAddTorus (Fin d)` lifts the 1D LSI to `isTorusLogSobolev_euclideanTorusHaar d` with
   dimension-free constant `1 / (8 * π ^ 2)`, together with `klDiv_le_euclideanTorusHaar`,
   `isTorusLogSobolev_tilted_euclideanTorusHaar`, and
   `isTorusLogSobolev_tilted_euclideanTorusHaar_of_norm_le`.
4. **Sharpness witnesses**: `cosMode d` saturates Poincaré (`integral_cosMode_eq_zero`,
   `variance_cosMode_eq_half`, `integral_norm_torusGrad_cosMode_sq_eq`), and `1 + ε * cosMode d`
   refutes `IsTorusLogSobolev (euclideanTorusHaar (d + 1)) κ` for every `κ < 1 / (8 * π ^ 2)`
   (`not_isTorusLogSobolev_euclideanTorusHaar_lt`).

## Main declarations

* `PaperLib.ProbabilityTheory.wirtinger_euclideanTorus_one`,
  `PaperLib.ProbabilityTheory.variance_euclideanTorusHaar_one_le`,
  `PaperLib.ProbabilityTheory.integral_norm_torusGrad_sq_le_laplacian_one`.
* `PaperLib.ProbabilityTheory.isTorusLogSobolev_euclideanTorusHaar_one`,
  `PaperLib.ProbabilityTheory.klDiv_le_euclideanTorusHaar_one`.
* `PaperLib.ProbabilityTheory.isTorusLogSobolev_euclideanTorusHaar`,
  `PaperLib.ProbabilityTheory.klDiv_le_euclideanTorusHaar`,
  `PaperLib.ProbabilityTheory.isTorusLogSobolev_tilted_euclideanTorusHaar`,
  `PaperLib.ProbabilityTheory.isTorusLogSobolev_tilted_euclideanTorusHaar_of_norm_le`.
* `PaperLib.ProbabilityTheory.integral_cosMode_eq_zero`,
  `PaperLib.ProbabilityTheory.variance_cosMode_eq_half`,
  `PaperLib.ProbabilityTheory.integral_norm_torusGrad_cosMode_sq_eq`,
  `PaperLib.ProbabilityTheory.not_isTorusLogSobolev_euclideanTorusHaar_lt`.
-/

public section

noncomputable section

open Complex Filter Function InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
  Topology
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. One-Dimensional Torus Calculus and Wirtinger's Inequality -/

section Wirtinger

private def mk1 (s : ℝ) : Dynamics.EuclideanTorus 1 :=
  Dynamics.euclideanTorusMk 1 (WithLp.toLp 2 (fun _ : Fin 1 ↦ s))

private lemma mk1_ofLp (x : EuclideanSpace ℝ (Fin 1)) :
    mk1 (x.ofLp 0) = Dynamics.euclideanTorusMk 1 x := by
  have hx : WithLp.toLp 2 (fun _ : Fin 1 ↦ x.ofLp 0) = x := by ext i; fin_cases i; rfl
  rw [mk1, hx]

private lemma integrable_torus_of_continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Dynamics.EuclideanTorus d → E} (hf : Continuous f) :
    Integrable f (euclideanTorusHaar d) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private def torusDeriv (f : Dynamics.EuclideanTorus 1 → ℝ)
    (z : Dynamics.EuclideanTorus 1) : ℝ :=
  (torusGrad f z).ofLp 0

private lemma torusDeriv_mk (f : Dynamics.EuclideanTorus 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    torusDeriv f (Dynamics.euclideanTorusMk 1 x) =
      fderiv ℝ (f ∘ Dynamics.euclideanTorusMk 1) x (EuclideanSpace.single 0 1) := by
  rw [torusDeriv, torusGrad_mk, ← inner_gradient_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

private lemma norm_torusGrad_sq_eq_torusDeriv_sq (f : Dynamics.EuclideanTorus 1 → ℝ)
    (z : Dynamics.EuclideanTorus 1) :
    ‖torusGrad f z‖ ^ 2 = torusDeriv f z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [torusDeriv, Real.norm_eq_abs, sq_abs]

private lemma inner_torusGrad_eq_mul_torusDeriv (f g : Dynamics.EuclideanTorus 1 → ℝ)
    (z : Dynamics.EuclideanTorus 1) :
    inner ℝ (torusGrad f z) (torusGrad g z) = torusDeriv f z * torusDeriv g z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
  simp [torusDeriv, mul_comm]

private lemma isTorusContDiff_torusDeriv {m k : ℕ∞ω} {f : Dynamics.EuclideanTorus 1 → ℝ}
    (hf : IsTorusContDiff k f) (hmk : m + 1 ≤ k) : IsTorusContDiff m (torusDeriv f) := by
  rw [isTorusContDiff_iff]
  change ContDiff ℝ m ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ∘
    (torusGrad f ∘ Dynamics.euclideanTorusMk 1))
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp
    ((isTorusContDiff_iff m (torusGrad f)).mp (isTorusContDiff_torusGrad hf hmk))

private lemma continuous_torusDeriv {f : Dynamics.EuclideanTorus 1 → ℝ} (hf : IsTorusContDiff 1 f) :
    Continuous (torusDeriv f) :=
  (isTorusContDiff_torusDeriv (m := 0) hf (by simp)).continuous

private lemma euclideanTorusLaplacian_one_eq_torusDeriv {f : Dynamics.EuclideanTorus 1 → ℝ}
    (hf : IsTorusContDiff 2 f) (z : Dynamics.EuclideanTorus 1) :
    euclideanTorusLaplacian f z = torusDeriv (torusDeriv f) z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk 1 z
  rw [euclideanTorusLaplacian_eq_torusDiv_torusGrad hf, torusDiv_mk, Fin.sum_univ_one,
    torusDeriv_mk]
  have hgrad_cd : ContDiff ℝ 1 (torusGrad f ∘ Dynamics.euclideanTorusMk 1) :=
    (isTorusContDiff_iff 1 (torusGrad f)).mp (isTorusContDiff_torusGrad hf (by norm_num))
  have hcomp : torusDeriv f ∘ Dynamics.euclideanTorusMk 1 =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ∘ (torusGrad f ∘ Dynamics.euclideanTorusMk 1) :=
    rfl
  rw [hcomp, ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp x
    (hgrad_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv]
  rfl

private lemma integral_torusDeriv_eq_zero {f : Dynamics.EuclideanTorus 1 → ℝ}
    (hf : IsTorusContDiff 1 f) :
    ∫ z, torusDeriv f z ∂euclideanTorusHaar 1 = 0 := by
  let X : Dynamics.EuclideanTorus 1 → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ f z • EuclideanSpace.single (0 : Fin 1) 1
  have hdiv : ∀ z, torusDiv X z = torusDeriv f z := fun z ↦ by
    have hdiv0 : torusDiv (fun _ : Dynamics.EuclideanTorus 1 ↦
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) z = 0 := by
      obtain ⟨y, rfl⟩ := Dynamics.surjective_euclideanTorusMk 1 z
      have hc : (fun _ : Dynamics.EuclideanTorus 1 ↦
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∘ Dynamics.euclideanTorusMk 1 =
          fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := rfl
      rw [torusDiv_mk, hc]; simp [fderiv_const_apply]
    rw [show X = fun w ↦ f w • EuclideanSpace.single (0 : Fin 1) 1 from rfl,
      torusDiv_smul hf (isTorusContDiff_const 1 _) z, hdiv0, mul_zero, zero_add]
    obtain ⟨y, rfl⟩ := Dynamics.surjective_euclideanTorusMk 1 z
    rw [torusDeriv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp
  have h0 := integral_torusDiv_eq_zero
    (hf.smul (isTorusContDiff_const 1 (EuclideanSpace.single 0 1)))
  have hdiv_fun : (fun z ↦ torusDiv (fun z ↦ f z • EuclideanSpace.single 0 1) z) = torusDeriv f :=
    funext hdiv
  rwa [hdiv_fun] at h0

private lemma hasDerivAt_mk1 {g : Dynamics.EuclideanTorus 1 → ℝ} (hg : IsTorusContDiff 1 g)
    (t : ℝ) : HasDerivAt (fun s : ℝ ↦ g (mk1 s)) (torusDeriv g (mk1 t)) t := by
  let v₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hpath : (fun s : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ s)) = fun s ↦ s • v₀ := by
    ext s i; fin_cases i; simp [v₀]
  have hlin : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ s)) v₀ t := by
    rw [hpath]; simpa using (hasDerivAt_id t).smul_const v₀
  have hd := (((isTorusContDiff_iff 1 g).mp hg).differentiable one_ne_zero
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))).hasFDerivAt
  rw [mk1, torusDeriv_mk]
  exact hd.comp_hasDerivAt t hlin

private lemma integral_euclideanTorusHaar_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Dynamics.EuclideanTorus 1 → E) :
    ∫ z, f z ∂euclideanTorusHaar 1 = ∫ t in (0 : ℝ)..1, f (mk1 t) := by
  rw [integral_euclideanTorusHaar_eq_setIntegral_Ioc 1 f]
  let Φ : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving Φ volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hpre : Φ ⁻¹' Ioc (0 : ℝ) 1 = {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x.ofLp i ∈ Ioc 0 1} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, Φ, MeasurableEquiv.trans_apply,
      MeasurableEquiv.coe_toLp_symm, MeasurableEquiv.funUnique_apply, Unique.forall_iff,
      Fin.default_eq_zero]
  have hsymm : ∀ t : ℝ, Φ.symm t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := fun t ↦ by
    ext i; fin_cases i; rfl
  rw [← hpre]
  have hcongr : ∫ x in Φ ⁻¹' Ioc (0 : ℝ) 1, f (Dynamics.euclideanTorusMk 1 (Φ.symm (Φ x))) =
      ∫ x in Φ ⁻¹' Ioc (0 : ℝ) 1, f (Dynamics.euclideanTorusMk 1 x) :=
    setIntegral_congr_fun (measurableSet_Ioc.preimage Φ.measurable) fun x _ ↦ by
      rw [Φ.symm_apply_apply]
  rw [← hcongr, hmp.setIntegral_preimage_emb Φ.measurableEmbedding
    (fun t ↦ f (Dynamics.euclideanTorusMk 1 (Φ.symm t))) (Ioc 0 1)]
  simp_rw [hsymm, mk1]
  exact (intervalIntegral.integral_of_le zero_le_one).symm

/-- **Wirtinger's inequality on `Dynamics.EuclideanTorus 1`**: every `C¹` function `g` satisfies
`∫ (g - ∫ g)² dHaar ≤ (1 / (4π²)) * ∫ ‖∇g‖² dHaar`. -/
theorem wirtinger_euclideanTorus_one {g : Dynamics.EuclideanTorus 1 → ℝ}
    (hg : IsTorusContDiff 1 g) :
    ∫ z, (g z - ∫ w, g w ∂euclideanTorusHaar 1) ^ 2 ∂euclideanTorusHaar 1 ≤
      (1 / (4 * π ^ 2)) * ∫ z, ‖torusGrad g z‖ ^ 2 ∂euclideanTorusHaar 1 := by
  let m : ℝ := ∫ w, g w ∂euclideanTorusHaar 1
  let γ : ℝ → ℝ := fun t ↦ g (mk1 t)
  let γ' : ℝ → ℝ := fun t ↦ torusDeriv g (mk1 t)
  let hC : ℝ → ℂ := fun t ↦ ((γ t - m : ℝ) : ℂ)
  let γC' : ℝ → ℂ := fun t ↦ (γ' t : ℂ)
  have hmk1_cont : Continuous mk1 :=
    (Dynamics.continuous_euclideanTorusMk 1).comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id))
  have hγ_per : γ 1 = γ 0 := by
    dsimp [γ, mk1]
    have hlat : WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) -
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ Dynamics.euclideanIntLattice 1 :=
      ⟨fun _ ↦ 1, by ext i; fin_cases i; simp⟩
    rw [Dynamics.euclideanTorusMk_eq_iff.mpr hlat]
  have hγ_cont : Continuous γ := hg.continuous.comp hmk1_cont
  have hhC_cont : Continuous hC := Complex.continuous_ofReal.comp (hγ_cont.sub continuous_const)
  have hγC'_cont : Continuous γC' :=
    Complex.continuous_ofReal.comp ((continuous_torusDeriv hg).comp hmk1_cont)
  have memLp_Ioc {u : ℝ → ℂ} (hu : Continuous u) : MemLp u 2 (volume.restrict (Ioc 0 1)) :=
    (memLp_norm_iff hu.aestronglyMeasurable.restrict).mp
      ((memLp_two_iff_integrable_sq hu.norm.aestronglyMeasurable.restrict).mpr
        ((hu.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self))
  have hab : (0 : ℝ) < 1 := zero_lt_one
  have hc0 : fourierCoeffOn hab hC 0 = 0 := by
    rw [fourierCoeffOn_eq_integral, neg_zero]
    simp_rw [fourier_zero, one_smul]
    have hm_int : ∫ t in (0 : ℝ)..1, (γ t - m) = 0 := by
      rw [intervalIntegral.integral_sub (hγ_cont.intervalIntegrable 0 1) intervalIntegrable_const,
        (integral_euclideanTorusHaar_one g).symm, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero, one_mul, sub_self]
    have hfun : (fun t : ℝ ↦ hC t) = fun t ↦ ((γ t - m : ℝ) : ℂ) := rfl
    rw [hfun, intervalIntegral.integral_ofReal, hm_int]; simp
  have hterm : ∀ n : ℤ,
      4 * π ^ 2 * ‖fourierCoeffOn hab hC n‖ ^ 2 ≤ ‖fourierCoeffOn hab γC' n‖ ^ 2 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hc0, norm_zero, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
    · have hfc := fourierCoeffOn_of_hasDerivAt hab hn
        (fun t _ ↦ ((hasDerivAt_mk1 hg t).sub_const m).ofReal_comp)
        (hγC'_cont.intervalIntegrable 0 1)
      have h10 : hC 1 - hC 0 = 0 := by dsimp [hC]; rw [hγ_per, sub_self]
      rw [h10, mul_zero, zero_sub] at hfc
      rw [hfc, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_mul, Complex.norm_mul,
        Complex.norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
        show ((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) = 1 by norm_num, one_mul, mul_pow, div_pow, one_pow]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        nlinarith [sq_abs (n : ℝ)]
      have hrew : 4 * π ^ 2 * ((1 / (2 * π * |(n : ℝ)|) ^ 2) * ‖fourierCoeffOn hab γC' n‖ ^ 2) =
          (1 / (n : ℝ) ^ 2) * ‖fourierCoeffOn hab γC' n‖ ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]
        field_simp [Real.pi_pos.ne', (Int.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]; ring
      rw [hrew]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      rw [one_div, inv_le_one₀ (by positivity)]
      exact hn1
  have hle := hasSum_le hterm ((hasSum_sq_fourierCoeffOn hab (memLp_Ioc hhC_cont)).mul_left
    (4 * π ^ 2)) (hasSum_sq_fourierCoeffOn hab (memLp_Ioc hγC'_cont))
  have hlhs : ∫ t in (0 : ℝ)..1, ‖hC t‖ ^ 2 = ∫ z, (g z - m) ^ 2 ∂euclideanTorusHaar 1 := by
    rw [integral_euclideanTorusHaar_one (fun z ↦ (g z - m) ^ 2)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [hC, γ]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrhs : ∫ t in (0 : ℝ)..1, ‖γC' t‖ ^ 2 =
      ∫ z, ‖torusGrad g z‖ ^ 2 ∂euclideanTorusHaar 1 := by
    rw [integral_euclideanTorusHaar_one (fun z ↦ ‖torusGrad g z‖ ^ 2)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [norm_torusGrad_sq_eq_torusDeriv_sq]
    dsimp only [γC', γ']; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [sub_zero, inv_one, one_smul] at hle
  rw [hlhs, hrhs] at hle
  rw [one_div, inv_mul_eq_div, le_div_iff₀' (by positivity : (0 : ℝ) < 4 * π ^ 2)]
  exact hle

/-- **Wirtinger's inequality in variance form** on `Dynamics.EuclideanTorus 1`: for every `C¹`
function `g`, `variance g (euclideanTorusHaar 1) ≤ (1 / (4π²)) * ∫ ‖∇g‖² dHaar`. -/
theorem variance_euclideanTorusHaar_one_le {g : Dynamics.EuclideanTorus 1 → ℝ}
    (hg : IsTorusContDiff 1 g) :
    variance g (euclideanTorusHaar 1) ≤
      (1 / (4 * π ^ 2)) * ∫ z, ‖torusGrad g z‖ ^ 2 ∂euclideanTorusHaar 1 := by
  rw [variance_eq_integral hg.continuous.aemeasurable]
  exact wirtinger_euclideanTorus_one hg

/-- **Second-order Wirtinger inequality** on `Dynamics.EuclideanTorus 1`: for every `C²` function
`g`, `∫ ‖∇g‖² dHaar ≤ (1 / (4π²)) * ∫ (Δg)² dHaar`. -/
theorem integral_norm_torusGrad_sq_le_laplacian_one {g : Dynamics.EuclideanTorus 1 → ℝ}
    (hg : IsTorusContDiff 2 g) :
    ∫ z, ‖torusGrad g z‖ ^ 2 ∂euclideanTorusHaar 1 ≤
      (1 / (4 * π ^ 2)) * ∫ z, euclideanTorusLaplacian g z ^ 2 ∂euclideanTorusHaar 1 := by
  have hw := wirtinger_euclideanTorus_one (isTorusContDiff_torusDeriv (m := 1) hg (by norm_num))
  have h0 : ∫ w, torusDeriv g w ∂euclideanTorusHaar 1 = 0 :=
    integral_torusDeriv_eq_zero (hg.of_le (by norm_num))
  simp_rw [h0, sub_zero, ← norm_torusGrad_sq_eq_torusDeriv_sq] at hw
  have hlap : (fun z ↦ ‖torusGrad (torusDeriv g) z‖ ^ 2) =
      fun z ↦ euclideanTorusLaplacian g z ^ 2 :=
    funext fun z ↦ by
      rw [norm_torusGrad_sq_eq_torusDeriv_sq, euclideanTorusLaplacian_one_eq_torusDeriv hg z]
  rwa [hlap] at hw

end Wirtinger

/-! ### 2. Bakry–Gentil–Ledoux Heat-Semigroup Proof of the 1D Torus LSI -/

section OneDimLSI

private lemma torusDeriv_euclideanTorusHeatSemigroup {t : ℝ} (ht : 0 < t)
    {f : Dynamics.EuclideanTorus 1 → ℝ} (hf : IsTorusContDiff 1 f)
    (z : Dynamics.EuclideanTorus 1) :
    torusDeriv (euclideanTorusHeatSemigroup t f) z =
      euclideanTorusHeatSemigroup t (torusDeriv f) z := by
  rw [torusDeriv,
    torusGrad_euclideanTorusHeatSemigroup_eq ht (HasTorusWeakGrad.of_isTorusContDiff hf) z]
  rw [euclideanTorusHeatSemigroup_eq_integral_torusHeatKernel ht
      (integrable_torus_of_continuous (continuous_torusGrad hf)),
    euclideanTorusHeatSemigroup_eq_integral_torusHeatKernel ht
      (integrable_torus_of_continuous (continuous_torusDeriv hf))]
  let P : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hint : Integrable (fun w ↦ UnitAddTorus.torusHeatKernel 1 t
      (Dynamics.euclideanTorusHomeomorphUnitAddTorus 1 (z - w)) • torusGrad f w)
      (euclideanTorusHaar 1) := by
    have hKc : Continuous fun w ↦ UnitAddTorus.torusHeatKernel 1 t
        (Dynamics.euclideanTorusHomeomorphUnitAddTorus 1 (z - w)) :=
      (UnitAddTorus.continuous_torusHeatKernel ht).comp
        ((Dynamics.euclideanTorusHomeomorphUnitAddTorus 1).continuous.comp
          (continuous_const.sub continuous_id))
    exact integrable_torus_of_continuous (hKc.smul (continuous_torusGrad hf))
  change P (∫ w, UnitAddTorus.torusHeatKernel 1 t
      (Dynamics.euclideanTorusHomeomorphUnitAddTorus 1 (z - w)) • torusGrad f w
        ∂euclideanTorusHaar 1) = _
  rw [← P.integral_comp_comm hint]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only [P]; rw [ContinuousLinearMap.map_smul, smul_eq_mul]; rfl

private lemma euclideanTorusLaplacian_euclideanTorusHeatSemigroup {t : ℝ} (ht : 0 < t)
    {f : Dynamics.EuclideanTorus 1 → ℝ} (hf : IsTorusContDiff 2 f)
    (z : Dynamics.EuclideanTorus 1) :
    euclideanTorusLaplacian (euclideanTorusHeatSemigroup t f) z =
      euclideanTorusHeatSemigroup t (euclideanTorusLaplacian f) z := by
  have h2 : IsTorusContDiff 2 (euclideanTorusHeatSemigroup t f) :=
    (isTorusContDiff_euclideanTorusHeatSemigroup ht
      hf.integrable_euclideanTorusHaar).of_le (by simp)
  have heq : torusDeriv (euclideanTorusHeatSemigroup t f) =
      euclideanTorusHeatSemigroup t (torusDeriv f) :=
    funext (torusDeriv_euclideanTorusHeatSemigroup ht (hf.of_le (by norm_num)))
  rw [euclideanTorusLaplacian_one_eq_torusDeriv h2 z, heq,
    torusDeriv_euclideanTorusHeatSemigroup ht
      (isTorusContDiff_torusDeriv (m := 1) hf (by norm_num)) z]
  congr 1; ext w; exact (euclideanTorusLaplacian_one_eq_torusDeriv hf w).symm

private lemma hasDerivAt_euclideanTorusHeatSemigroup_real {t : ℝ} (ht : 0 < t)
    {u : Dynamics.EuclideanTorus 1 → ℝ} (hu : Continuous u) (z : Dynamics.EuclideanTorus 1) :
    HasDerivAt (fun s ↦ euclideanTorusHeatSemigroup s u z)
      (euclideanTorusLaplacian (euclideanTorusHeatSemigroup t u) z) t := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk 1 z
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hu.norm.continuousOn
  have hderiv := TauCeti.hasDerivAt_heatKernel_convolution (g := u ∘ Dynamics.euclideanTorusMk 1)
    ht (ae_of_all _ fun y ↦ hM ⟨_, mem_univ _, rfl⟩) x
  have hconv : (TauCeti.heatKernel t ⋆ (u ∘ Dynamics.euclideanTorusMk 1)) =
      euclideanTorusHeatSemigroup t u ∘ Dynamics.euclideanTorusMk 1 :=
    funext fun y ↦ (euclideanTorusHeatSemigroup_mk t u y).symm
  rw [hconv] at hderiv
  simpa only [← euclideanTorusHeatSemigroup_mk, ← euclideanTorusLaplacian_mk] using hderiv

private lemma bgl_fisher_integrand_identity {pt : Dynamics.EuclideanTorus 1 → ℝ}
    (hpt_cd : IsTorusContDiff ∞ pt) (hpt_pos : ∀ z, 0 < pt z) :
    let p' := torusDeriv pt
    let p'' := euclideanTorusLaplacian pt
    let p''' := torusDeriv p''
    ∫ z, (2 * p' z * p''' z * pt z - p' z ^ 2 * p'' z) / pt z ^ 2 ∂euclideanTorusHaar 1 ≤
      -(8 * π ^ 2) * ∫ z, p' z ^ 2 / pt z ∂euclideanTorusHaar 1 := by
  intro p' p'' p'''
  have hp'_cd : IsTorusContDiff ∞ p' := isTorusContDiff_torusDeriv hpt_cd (by simp)
  have hp''_cd : IsTorusContDiff ∞ p'' := isTorusContDiff_euclideanTorusLaplacian hpt_cd (by simp)
  let u : Dynamics.EuclideanTorus 1 → ℝ := fun z ↦ Real.sqrt (pt z)
  have hu_cd : IsTorusContDiff ∞ u := hpt_cd.sqrt hpt_pos
  have hu_pos : ∀ z, 0 < u z := fun z ↦ Real.sqrt_pos.mpr (hpt_pos z)
  let u' := torusDeriv u
  let u'' := euclideanTorusLaplacian u
  have hu'_cd : IsTorusContDiff ∞ u' := isTorusContDiff_torusDeriv hu_cd (by simp)
  have hu''_cd : IsTorusContDiff ∞ u'' := isTorusContDiff_euclideanTorusLaplacian hu_cd (by simp)
  have hpt_u : ∀ z, pt z = u z ^ 2 := fun z ↦ (Real.sq_sqrt (hpt_pos z).le).symm
  have hp'_u : ∀ z, p' z = 2 * u z * u' z := fun z ↦ by
    have hsq : pt = fun w ↦ u w * u w := funext fun w ↦ by rw [hpt_u w, sq]
    change torusDeriv pt z = _
    rw [hsq, torusDeriv, torusGrad_mul (hu_cd.of_le (by simp)) (hu_cd.of_le (by simp))]
    simp [u', torusDeriv]; ring
  have hp''_u : ∀ z, p'' z = 2 * u' z ^ 2 + 2 * u z * u'' z := fun z ↦ by
    have heq : p' = fun w ↦ 2 * (u w * u' w) := funext fun w ↦ by rw [hp'_u w]; ring
    have hprod : torusDeriv (fun w ↦ 2 * (u w * u' w)) z =
        2 * (u z * torusDeriv u' z + u' z * u' z) := by
      rw [torusDeriv, show (fun w ↦ 2 * (u w * u' w)) = (2 : ℝ) • fun w ↦ u w * u' w from rfl,
        torusGrad_smul, torusGrad_mul (hu_cd.of_le (by simp)) (hu'_cd.of_le (by simp))]
      simp [u', torusDeriv]; ring
    dsimp only [p'', u'']
    rw [euclideanTorusLaplacian_one_eq_torusDeriv (hpt_cd.of_le (by simp)) z,
      show torusDeriv pt = fun w ↦ 2 * (u w * u' w) from heq, hprod,
      ← euclideanTorusLaplacian_one_eq_torusDeriv (hu_cd.of_le (by simp)) z]
    ring
  let Φ₁ : Dynamics.EuclideanTorus 1 → ℝ := fun z ↦ 2 * p' z * p'' z / pt z - p' z ^ 3 / pt z ^ 2
  have hΦ₁_cd : IsTorusContDiff 1 Φ₁ :=
    ((((hp'_cd.const_smul 2).mul hp''_cd).div hpt_cd fun z ↦ (hpt_pos z).ne').sub
      ((hp'_cd.pow 3).div (hpt_cd.pow 2) fun z ↦ pow_ne_zero 2 (hpt_pos z).ne')).of_le (by simp)
  have hΦ₁_deriv : ∀ z, torusDeriv Φ₁ z =
      (2 * p' z * p''' z * pt z - p' z ^ 2 * p'' z) / pt z ^ 2 +
        2 * (p'' z / pt z - p' z ^ 2 / pt z ^ 2) ^ 2 * pt z := fun z ↦ by
    obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk 1 z
    have hderiv_eq : ∀ w, HasDerivAt (fun s ↦ Φ₁ (mk1 s))
        ((2 * p' (mk1 w) * p''' (mk1 w) * pt (mk1 w) - p' (mk1 w) ^ 2 * p'' (mk1 w)) /
            pt (mk1 w) ^ 2 +
          2 * (p'' (mk1 w) / pt (mk1 w) - p' (mk1 w) ^ 2 / pt (mk1 w) ^ 2) ^ 2 * pt (mk1 w)) w :=
      fun w ↦ by
        let q0 := hasDerivAt_mk1 (hpt_cd.of_le (by simp)) w
        let q1 := hasDerivAt_mk1 (hp'_cd.of_le (by simp)) w
        let q2 := hasDerivAt_mk1 (hp''_cd.of_le (by simp)) w
        rw [← euclideanTorusLaplacian_one_eq_torusDeriv (hpt_cd.of_le (by simp))] at q1
        refine ((((q1.const_mul 2).mul q2).div q0 (hpt_pos _).ne').sub
          ((q1.pow 3).div (q0.pow 2) (pow_ne_zero 2 (hpt_pos _).ne'))).congr_deriv ?_
        dsimp only [Pi.pow_apply, Pi.mul_apply, p''', p'', p']
        field_simp [(hpt_pos _).ne']; ring
    rw [← mk1_ofLp x]
    exact (hasDerivAt_mk1 hΦ₁_cd (x.ofLp 0)).unique (hderiv_eq (x.ofLp 0))
  let Φ₂ : Dynamics.EuclideanTorus 1 → ℝ := fun z ↦ u' z ^ 3 / u z
  have hΦ₂_cd : IsTorusContDiff 1 Φ₂ :=
    ((hu'_cd.pow 3).div hu_cd fun z ↦ (hu_pos z).ne').of_le (by simp)
  have hΦ₂_deriv : ∀ z, torusDeriv Φ₂ z = 3 * u' z ^ 2 * u'' z / u z - u' z ^ 4 / u z ^ 2 :=
    fun z ↦ by
      obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk 1 z
      have hderiv_eq : ∀ w, HasDerivAt (fun s ↦ Φ₂ (mk1 s))
          (3 * u' (mk1 w) ^ 2 * u'' (mk1 w) / u (mk1 w) - u' (mk1 w) ^ 4 / u (mk1 w) ^ 2) w :=
        fun w ↦ by
          let r0 := hasDerivAt_mk1 (hu_cd.of_le (by simp)) w
          let r1 := hasDerivAt_mk1 (hu'_cd.of_le (by simp)) w
          rw [← euclideanTorusLaplacian_one_eq_torusDeriv (hu_cd.of_le (by simp))] at r1
          refine ((r1.pow 3).div r0 (hu_pos _).ne').congr_deriv ?_
          dsimp only [Pi.pow_apply, u'', u']; field_simp [(hu_pos _).ne']; ring
      rw [← mk1_ofLp x]
      exact (hasDerivAt_mk1 hΦ₂_cd (x.ofLp 0)).unique (hderiv_eq (x.ofLp 0))
  have hpt_comb : ∀ z, (2 * p' z * p''' z * pt z - p' z ^ 2 * p'' z) / pt z ^ 2 =
      -8 * u'' z ^ 2 - (8 / 3) * (u' z ^ 4 / u z ^ 2) +
        (torusDeriv Φ₁ z + (16 / 3) * torusDeriv Φ₂ z) := fun z ↦ by
    have h1 := hΦ₁_deriv z
    have h2 : 2 * (p'' z / pt z - p' z ^ 2 / pt z ^ 2) ^ 2 * pt z =
        8 * u'' z ^ 2 + (8 / 3) * (u' z ^ 4 / u z ^ 2) - (16 / 3) * torusDeriv Φ₂ z := by
      rw [hΦ₂_deriv z, hpt_u z, hp'_u z, hp''_u z]; field_simp [(hu_pos z).ne']; ring
    linarith
  have hint_u'' : Integrable (fun z ↦ u'' z ^ 2) (euclideanTorusHaar 1) :=
    integrable_torus_of_continuous (hu''_cd.continuous.pow 2)
  have hint_u4 : Integrable (fun z ↦ u' z ^ 4 / u z ^ 2) (euclideanTorusHaar 1) :=
    integrable_torus_of_continuous ((hu'_cd.continuous.pow 4).div (hu_cd.continuous.pow 2)
      fun z ↦ pow_ne_zero 2 (hu_pos z).ne')
  have hint_d1 : Integrable (torusDeriv Φ₁) (euclideanTorusHaar 1) :=
    integrable_torus_of_continuous (continuous_torusDeriv hΦ₁_cd)
  have hint_d2 : Integrable (torusDeriv Φ₂) (euclideanTorusHaar 1) :=
    integrable_torus_of_continuous (continuous_torusDeriv hΦ₂_cd)
  have hI'_eq : ∫ z, (2 * p' z * p''' z * pt z - p' z ^ 2 * p'' z) / pt z ^ 2
        ∂euclideanTorusHaar 1 =
      -8 * ∫ z, u'' z ^ 2 ∂euclideanTorusHaar 1 -
        (8 / 3) * ∫ z, u' z ^ 4 / u z ^ 2 ∂euclideanTorusHaar 1 := by
    have hadd1 := integral_add ((hint_u''.const_mul (-8)).sub (hint_u4.const_mul (8 / 3)))
      (hint_d1.add (hint_d2.const_mul (16 / 3)))
    have hadd2 := integral_add hint_d1 (hint_d2.const_mul (16 / 3))
    have hsub1 := integral_sub (hint_u''.const_mul (-8)) (hint_u4.const_mul (8 / 3))
    dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hadd2 hsub1
    rw [show (fun z ↦ (2 * p' z * p''' z * pt z - p' z ^ 2 * p'' z) / pt z ^ 2) =
        fun z ↦ (-8 * u'' z ^ 2 - (8 / 3) * (u' z ^ 4 / u z ^ 2)) +
          (torusDeriv Φ₁ z + (16 / 3) * torusDeriv Φ₂ z) from funext hpt_comb,
      hadd1, hadd2, integral_const_mul, integral_torusDeriv_eq_zero hΦ₁_cd,
      integral_torusDeriv_eq_zero hΦ₂_cd, mul_zero, add_zero, add_zero, hsub1,
      integral_const_mul, integral_const_mul]
  have h_u4_nn : 0 ≤ ∫ z, u' z ^ 4 / u z ^ 2 ∂euclideanTorusHaar 1 :=
    integral_nonneg fun z ↦ div_nonneg (by positivity) (sq_nonneg _)
  have hwirt := integral_norm_torusGrad_sq_le_laplacian_one (hu_cd.of_le (by norm_num))
  have hI_u : ∫ z, p' z ^ 2 / pt z ∂euclideanTorusHaar 1 =
      4 * ∫ z, ‖torusGrad u z‖ ^ 2 ∂euclideanTorusHaar 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [norm_torusGrad_sq_eq_torusDeriv_sq, show torusDeriv u z = u' z from rfl, hpt_u z, hp'_u z]
    field_simp [(hu_pos z).ne']; ring
  rw [hI'_eq, hI_u]
  have hpi_w : 4 * π ^ 2 * ∫ z, ‖torusGrad u z‖ ^ 2 ∂euclideanTorusHaar 1 ≤
      ∫ z, u'' z ^ 2 ∂euclideanTorusHaar 1 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' (by positivity : (0 : ℝ) < 4 * π ^ 2)] at hwirt
    exact hwirt
  linarith

private lemma bgl_heat_tendsto_one {p₀ : Dynamics.EuclideanTorus 1 → ℝ}
    (hp₀_cd : IsTorusContDiff ∞ p₀) (hp₀_pos : ∀ z, 0 < p₀ z)
    (hp₀_mass : ∫ z, p₀ z ∂euclideanTorusHaar 1 = 1) (M₀ : ℝ) (hM₀ : ∀ z, p₀ z ≤ M₀)
    (z : Dynamics.EuclideanTorus 1) :
    Tendsto (fun T ↦ euclideanTorusHeatSemigroup T p₀ z) atTop (𝓝 1) := by
  obtain ⟨C_ker, _, hC_ker⟩ := UnitAddTorus.exists_bound_torusHeatKernel_sub_one_ge_one 1
  have : 0 ≤ M₀ := (hp₀_pos z).le.trans (hM₀ z)
  have hzero : Tendsto (fun T : ℝ ↦ C_ker * Real.exp (-2 * π ^ 2 * T) * M₀) atTop (𝓝 0) := by
    have hneg : -2 * π ^ 2 < 0 := by nlinarith [Real.pi_pos]
    simpa [mul_assoc] using ((Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)).const_mul C_ker).mul_const M₀
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Ici_mem_atTop (1 : ℝ), hzero.eventually (gt_mem_nhds hε)] with T (hT1 : 1 ≤ T) hTe
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  let K : Dynamics.EuclideanTorus 1 → ℝ := fun w ↦
    UnitAddTorus.torusHeatKernel 1 T (Dynamics.euclideanTorusHomeomorphUnitAddTorus 1 (z - w))
  have hKc : Continuous K := (UnitAddTorus.continuous_torusHeatKernel hT0).comp
    ((Dynamics.euclideanTorusHomeomorphUnitAddTorus 1).continuous.comp
      (continuous_const.sub continuous_id))
  rw [Real.dist_eq, euclideanTorusHeatSemigroup_eq_integral_torusHeatKernel hT0
    hp₀_cd.integrable_euclideanTorusHaar z]
  have hsub_i := integral_sub (integrable_torus_of_continuous (hKc.mul hp₀_cd.continuous))
    hp₀_cd.integrable_euclideanTorusHaar
  dsimp only [Pi.sub_apply, Pi.mul_apply] at hsub_i
  have hsub : (∫ w, K w • p₀ w ∂euclideanTorusHaar 1) - 1 =
      ∫ w, (K w - 1) * p₀ w ∂euclideanTorusHaar 1 := by
    rw [show (fun w ↦ K w • p₀ w) = fun w ↦ K w * p₀ w from rfl,
      show (fun w ↦ (K w - 1) * p₀ w) = fun w ↦ K w * p₀ w - p₀ w from funext fun w ↦ by ring,
      hsub_i, hp₀_mass]
  change |(∫ w, K w • p₀ w ∂euclideanTorusHaar 1) - 1| < ε
  rw [hsub]
  have habs_le : |∫ w, (K w - 1) * p₀ w ∂euclideanTorusHaar 1| ≤
      C_ker * Real.exp (-2 * π ^ 2 * T) * M₀ := by
    refine (abs_integral_le_integral_abs).trans <|
      (integral_mono
        (integrable_torus_of_continuous ((hKc.sub continuous_const).mul hp₀_cd.continuous)).abs
        (integrable_const (C_ker * Real.exp (-2 * π ^ 2 * T) * M₀)) fun w ↦ ?_).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    dsimp only [Pi.mul_apply, Pi.sub_apply]
    rw [abs_mul, abs_of_pos (hp₀_pos w)]
    exact mul_le_mul (hC_ker T hT1 _) (hM₀ w) (hp₀_pos w).le (by positivity)
  exact habs_le.trans_lt hTe

private lemma bgl_entropy_ineq_of_smooth_pos {p₀ : Dynamics.EuclideanTorus 1 → ℝ}
    (hp₀_cd : IsTorusContDiff ∞ p₀) (hp₀_pos : ∀ z, 0 < p₀ z)
    (hp₀_mass : ∫ z, p₀ z ∂euclideanTorusHaar 1 = 1) :
    ∫ z, p₀ z * Real.log (p₀ z) ∂euclideanTorusHaar 1 ≤
      (1 / (8 * π ^ 2)) * ∫ z, torusDeriv p₀ z ^ 2 / p₀ z ∂euclideanTorusHaar 1 := by
  obtain ⟨zmin, _, hzmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hp₀_cd.continuous.continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.bddAbove_image hp₀_cd.continuous.continuousOn
  set m₀ : ℝ := p₀ zmin
  have hm₀_pos : 0 < m₀ := hp₀_pos zmin
  have hp₀_mem : ∀ z, p₀ z ∈ Icc m₀ M₀ := fun z ↦ ⟨hzmin (mem_univ z), hM₀ ⟨z, mem_univ z, rfl⟩⟩
  have hM₀_nn : 0 ≤ M₀ := hm₀_pos.le.trans ((hp₀_mem 0).1.trans (hp₀_mem 0).2)
  have hp₀_int : Integrable p₀ (euclideanTorusHaar 1) := hp₀_cd.integrable_euclideanTorusHaar
  let p : ℝ → Dynamics.EuclideanTorus 1 → ℝ := fun t ↦ euclideanTorusHeatSemigroup t p₀
  have hp_cd (t : ℝ) (ht : 0 < t) : IsTorusContDiff ∞ (p t) :=
    isTorusContDiff_euclideanTorusHeatSemigroup ht hp₀_int
  have hp_mem (t : ℝ) (ht : 0 < t) (z : Dynamics.EuclideanTorus 1) : p t z ∈ Icc m₀ M₀ :=
    euclideanTorusHeatSemigroup_mem_Icc ht hp₀_int hp₀_mem z
  have hp_pos (t : ℝ) (ht : 0 < t) (z : Dynamics.EuclideanTorus 1) : 0 < p t z :=
    lt_of_lt_of_le hm₀_pos (hp_mem t ht z).1
  let dp₀ := torusDeriv p₀
  let d2p₀ := euclideanTorusLaplacian p₀
  let d3p₀ := torusDeriv d2p₀
  have hdp₀_cd : IsTorusContDiff ∞ dp₀ := isTorusContDiff_torusDeriv hp₀_cd (by simp)
  have hd2p₀_cd : IsTorusContDiff ∞ d2p₀ := isTorusContDiff_euclideanTorusLaplacian hp₀_cd (by simp)
  have hd3p₀_cd : IsTorusContDiff ∞ d3p₀ := isTorusContDiff_torusDeriv hd2p₀_cd (by simp)
  obtain ⟨C₁, hC₁⟩ := isCompact_univ.bddAbove_image hdp₀_cd.continuous.norm.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_univ.bddAbove_image hd2p₀_cd.continuous.norm.continuousOn
  obtain ⟨C₃, hC₃⟩ := isCompact_univ.bddAbove_image hd3p₀_cd.continuous.norm.continuousOn
  have hC₁_nn : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ ⟨0, mem_univ _, rfl⟩)
  have hC₂_nn : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ ⟨0, mem_univ _, rfl⟩)
  have hC₃_nn : 0 ≤ C₃ := (norm_nonneg _).trans (hC₃ ⟨0, mem_univ _, rfl⟩)
  have hp'_eq (t : ℝ) (ht : 0 < t) (z : Dynamics.EuclideanTorus 1) :
      torusDeriv (p t) z = euclideanTorusHeatSemigroup t dp₀ z :=
    torusDeriv_euclideanTorusHeatSemigroup ht (hp₀_cd.of_le (by simp)) z
  have hp''_eq (t : ℝ) (ht : 0 < t) (z : Dynamics.EuclideanTorus 1) :
      euclideanTorusLaplacian (p t) z = euclideanTorusHeatSemigroup t d2p₀ z :=
    euclideanTorusLaplacian_euclideanTorusHeatSemigroup ht (hp₀_cd.of_le (by simp)) z
  have hp'''_eq (t : ℝ) (ht : 0 < t) (z : Dynamics.EuclideanTorus 1) :
      torusDeriv (euclideanTorusLaplacian (p t)) z = euclideanTorusHeatSemigroup t d3p₀ z := by
    rw [show euclideanTorusLaplacian (p t) = euclideanTorusHeatSemigroup t d2p₀ from
      funext (hp''_eq t ht)]
    exact torusDeriv_euclideanTorusHeatSemigroup ht (hd2p₀_cd.of_le (by simp)) z
  have hp'_bdd (t : ℝ) (ht : 0 < t) (z : Dynamics.EuclideanTorus 1) :
      |torusDeriv (p t) z| ≤ C₁ := by
    rw [hp'_eq t ht z]
    exact norm_euclideanTorusHeatSemigroup_le ht (fun w ↦ hC₁ ⟨w, mem_univ w, rfl⟩) z
  have hp''_bdd (t : ℝ) (ht : 0 < t) (z : Dynamics.EuclideanTorus 1) :
      |euclideanTorusLaplacian (p t) z| ≤ C₂ := by
    rw [hp''_eq t ht z]
    exact norm_euclideanTorusHeatSemigroup_le ht (fun w ↦ hC₂ ⟨w, mem_univ w, rfl⟩) z
  have hp'''_bdd (t : ℝ) (ht : 0 < t) (z : Dynamics.EuclideanTorus 1) :
      |torusDeriv (euclideanTorusLaplacian (p t)) z| ≤ C₃ := by
    rw [hp'''_eq t ht z]
    exact norm_euclideanTorusHeatSemigroup_le ht (fun w ↦ hC₃ ⟨w, mem_univ w, rfl⟩) z
  have hdt_p (t : ℝ) (ht : 0 < t) (z : Dynamics.EuclideanTorus 1) :
      HasDerivAt (fun s ↦ p s z) (euclideanTorusLaplacian (p t) z) t :=
    hasDerivAt_euclideanTorusHeatSemigroup_real ht hp₀_cd.continuous z
  have hdt_p' (t : ℝ) (ht : 0 < t) (z : Dynamics.EuclideanTorus 1) :
      HasDerivAt (fun s ↦ torusDeriv (p s) z) (torusDeriv (euclideanTorusLaplacian (p t)) z) t := by
    have hd := hasDerivAt_euclideanTorusHeatSemigroup_real ht hdp₀_cd.continuous z
    have hd_val : euclideanTorusLaplacian (euclideanTorusHeatSemigroup t dp₀) z =
        torusDeriv (euclideanTorusLaplacian (p t)) z := by
      rw [hp'''_eq t ht z,
        euclideanTorusLaplacian_euclideanTorusHeatSemigroup ht (hdp₀_cd.of_le (by norm_num)) z]
      congr 1; ext w; dsimp only [d3p₀, d2p₀, dp₀]
      rw [euclideanTorusLaplacian_one_eq_torusDeriv (hdp₀_cd.of_le (by norm_num)) w,
        show euclideanTorusLaplacian p₀ = torusDeriv (torusDeriv p₀) from
          funext (euclideanTorusLaplacian_one_eq_torusDeriv (hp₀_cd.of_le (by norm_num)))]
    rw [hd_val] at hd
    exact hd.congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ hp'_eq s hs z)
  let H : ℝ → ℝ := fun t ↦ ∫ z, p t z * Real.log (p t z) ∂euclideanTorusHaar 1
  let I : ℝ → ℝ := fun t ↦ ∫ z, torusDeriv (p t) z ^ 2 / p t z ∂euclideanTorusHaar 1
  have hH_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt H (-I t) t := by
    let B_H : ℝ := (1 + max |Real.log m₀| |Real.log M₀|) * C₂
    let F'_H : ℝ → Dynamics.EuclideanTorus 1 → ℝ :=
      fun s z ↦ (1 + Real.log (p s z)) * euclideanTorusLaplacian (p s) z
    have hball_pos : ∀ s ∈ ball t (t / 2), 0 < s := fun s hs ↦ by
      rw [mem_ball, Real.dist_eq, abs_lt] at hs; linarith
    have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := euclideanTorusHaar 1)
      (F := fun s z ↦ p s z * Real.log (p s z)) (F' := F'_H) (bound := fun _ ↦ B_H)
      (ball_mem_nhds t (half_pos ht))
      (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦
        (Real.continuous_mul_log.comp (hp_cd s hs).continuous).aestronglyMeasurable)
      (integrable_torus_of_continuous (Real.continuous_mul_log.comp (hp_cd t ht).continuous))
      ((continuous_const.add ((hp_cd t ht).continuous.log fun z ↦ (hp_pos t ht z).ne')).mul
        (continuous_euclideanTorusLaplacian ((hp_cd t ht).of_le (by simp)))).aestronglyMeasurable
      (.of_forall fun z s hs ↦ by
        have hs0 := hball_pos s hs
        have hmem := hp_mem s hs0 z
        have hl : |Real.log (p s z)| ≤ max |Real.log m₀| |Real.log M₀| := abs_le.mpr
          ⟨(neg_le_neg (le_max_left _ _)).trans
              ((neg_abs_le _).trans (Real.log_le_log hm₀_pos hmem.1)),
            (Real.log_le_log (hp_pos s hs0 z) hmem.2).trans
              ((le_abs_self _).trans (le_max_right _ _))⟩
        have hlog : |1 + Real.log (p s z)| ≤ 1 + max |Real.log m₀| |Real.log M₀| :=
          (abs_add_le _ _).trans (by rw [abs_one]; exact add_le_add le_rfl hl)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hlog (hp''_bdd s hs0 z) (abs_nonneg _) (by positivity))
      (integrable_const B_H)
      (.of_forall fun z s hs ↦ by
        have hs0 := hball_pos s hs
        have hdp := hdt_p s hs0 z
        refine (hdp.mul ((Real.hasDerivAt_log (hp_pos s hs0 z).ne').comp s hdp)).congr_deriv ?_
        dsimp only [Function.comp_apply, F'_H]; field_simp [(hp_pos s hs0 z).ne']; ring)).2
    have hpt_cd := hp_cd t ht
    have hlog_cd := hpt_cd.log (hp_pos t ht)
    have hval : ∫ z, F'_H t z ∂euclideanTorusHaar 1 = -I t := by
      have hsplit : (fun z ↦ F'_H t z) =
          fun z ↦ euclideanTorusLaplacian (p t) z +
            Real.log (p t z) * euclideanTorusLaplacian (p t) z :=
        funext fun z ↦ by dsimp only [F'_H]; ring
      have hadd := integral_add
        (integrable_torus_of_continuous
          (continuous_euclideanTorusLaplacian (hpt_cd.of_le (by simp))))
        (integrable_torus_of_continuous
          (hlog_cd.continuous.mul (continuous_euclideanTorusLaplacian (hpt_cd.of_le (by simp)))))
      dsimp only [Pi.mul_apply] at hadd
      rw [hsplit, hadd,
        integral_euclideanTorusLaplacian_eq_zero (hpt_cd.of_le (by simp)), zero_add,
        integral_mul_euclideanTorusLaplacian_eq_neg_integral_inner_torusGrad
          (hlog_cd.of_le (by simp)) (hpt_cd.of_le (by simp))]
      congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_)
      have hgrad_log := torusGrad_log (hpt_cd.of_le (by simp)) (fun w ↦ (hp_pos t ht w).ne') z
      dsimp only; rw [inner_torusGrad_eq_mul_torusDeriv, torusDeriv, hgrad_log]
      simp [torusDeriv, div_eq_inv_mul, sq]; ring
    rwa [hval] at hderiv_int
  have hI_deriv (t : ℝ) (ht : 0 < t) :
      ∃ I' : ℝ, HasDerivAt I I' t ∧ I' ≤ -(8 * π ^ 2) * I t := by
    let B_I : ℝ := (2 * C₁ * C₃ * M₀ + C₁ ^ 2 * C₂) / m₀ ^ 2
    let F'_I : ℝ → Dynamics.EuclideanTorus 1 → ℝ := fun s z ↦
      (2 * torusDeriv (p s) z * torusDeriv (euclideanTorusLaplacian (p s)) z * p s z -
        torusDeriv (p s) z ^ 2 * euclideanTorusLaplacian (p s) z) / p s z ^ 2
    have hball_pos : ∀ s ∈ ball t (t / 2), 0 < s := fun s hs ↦ by
      rw [mem_ball, Real.dist_eq, abs_lt] at hs; linarith
    have hpc := hp_cd t ht
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := euclideanTorusHaar 1)
      (F := fun s z ↦ torusDeriv (p s) z ^ 2 / p s z) (F' := F'_I) (bound := fun _ ↦ B_I)
      (ball_mem_nhds t (half_pos ht))
      (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦
        (((continuous_torusDeriv ((hp_cd s hs).of_le (by simp))).pow 2).div
          (hp_cd s hs).continuous fun z ↦ (hp_pos s hs z).ne').aestronglyMeasurable)
      (integrable_torus_of_continuous
        (((continuous_torusDeriv (hpc.of_le (by simp))).pow 2).div
          hpc.continuous fun z ↦ (hp_pos t ht z).ne'))
      (by
        have hp1c := continuous_torusDeriv (hpc.of_le (by simp))
        have hp2c := continuous_euclideanTorusLaplacian (hpc.of_le (by simp))
        have hp3c :=
          continuous_torusDeriv (isTorusContDiff_euclideanTorusLaplacian (m := 1) hpc (by simp))
        exact (((((continuous_const.mul hp1c).mul hp3c).mul hpc.continuous).sub
          ((hp1c.pow 2).mul hp2c)).div (hpc.continuous.pow 2) fun z ↦
            pow_ne_zero 2 (hp_pos t ht z).ne').aestronglyMeasurable)
      (.of_forall fun z s hs ↦ by
        have hs0 := hball_pos s hs
        have hmem := hp_mem s hs0 z
        have h1 : |2 * torusDeriv (p s) z * torusDeriv (euclideanTorusLaplacian (p s)) z * p s z| ≤
            2 * C₁ * C₃ * M₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (hp_pos s hs0 z)]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hp'_bdd s hs0 z) zero_le_two)
            (hp'''_bdd s hs0 z) (abs_nonneg _) (by positivity)) hmem.2
            (hp_pos s hs0 z).le (by positivity)
        have h2 : |torusDeriv (p s) z ^ 2 * euclideanTorusLaplacian (p s) z| ≤ C₁ ^ 2 * C₂ := by
          rw [abs_mul, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hp'_bdd s hs0 z) 2)
            (hp''_bdd s hs0 z) (abs_nonneg _) (sq_nonneg C₁)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (hp_pos s hs0 z))]
        exact div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add h1 h2))
          (sq_pos_of_pos hm₀_pos) (pow_le_pow_left₀ hm₀_pos.le hmem.1 2))
      (integrable_const B_I)
      (.of_forall fun z s hs ↦ by
        have hs0 := hball_pos s hs
        refine (((hdt_p' s hs0 z).pow 2).div (hdt_p s hs0 z) (hp_pos s hs0 z).ne').congr_deriv ?_
        dsimp only [Pi.pow_apply, F'_I]; ring)).2
    exact ⟨∫ z, F'_I t z ∂euclideanTorusHaar 1, hderiv,
      bgl_fisher_integrand_identity (hp_cd t ht) (hp_pos t ht)⟩
  let Φ : ℝ → ℝ := fun t ↦ I t - 8 * π ^ 2 * H t
  have hΦ_anti : AntitoneOn Φ (Ioi (0 : ℝ)) := by
    have hΦ_diff : ∀ t ∈ Ioi (0 : ℝ), ∃ Φ', HasDerivAt Φ Φ' t ∧ Φ' ≤ 0 := fun t (ht : 0 < t) ↦ by
      obtain ⟨I', hI', hI'_le⟩ := hI_deriv t ht
      exact ⟨I' - 8 * π ^ 2 * (-I t), hI'.sub ((hH_deriv t ht).const_mul (8 * π ^ 2)),
        by linarith⟩
    exact antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht ↦ (hΦ_diff t ht).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hΦ_diff t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hΦ_diff t (interior_subset ht)).choose_spec.1.deriv]; exact
        (hΦ_diff t (interior_subset ht)).choose_spec.2
  have hI_nonneg : ∀ t > 0, 0 ≤ I t := fun t ht ↦
    integral_nonneg fun z ↦ div_nonneg (sq_nonneg _) (hp_pos t ht z).le
  obtain ⟨K_ml, hK_ml⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M₀)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have hH_tend_top : Tendsto H atTop (𝓝 0) := by
    have h0_eq :
        ∫ _ : Dynamics.EuclideanTorus 1, (1 : ℝ) * Real.log 1 ∂euclideanTorusHaar 1 = 0 := by
      simp
    rw [← h0_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K_ml)
      (Filter.Eventually.mono (Ioi_mem_atTop (0 : ℝ)) fun T (hT : 0 < T) ↦
        (Real.continuous_mul_log.comp (hp_cd T hT).continuous).aestronglyMeasurable)
      (Filter.Eventually.mono (Ioi_mem_atTop (0 : ℝ)) fun T (hT : 0 < T) ↦
        .of_forall fun z ↦ hK_ml _ ⟨(hp_pos T hT z).le, (hp_mem T hT z).2⟩)
      (integrable_const K_ml)
      (.of_forall fun z ↦ Real.continuous_mul_log.continuousAt.tendsto.comp
        (bgl_heat_tendsto_one hp₀_cd hp₀_pos hp₀_mass M₀ (fun w ↦ (hp₀_mem w).2) z))
  have h_pos_t : ∀ t > 0, 8 * π ^ 2 * H t ≤ I t := fun t ht ↦ by
    have htend : Tendsto (fun T ↦ 8 * π ^ 2 * (H t - H T)) atTop (𝓝 (8 * π ^ 2 * H t)) := by
      simpa using (tendsto_const_nhds.sub hH_tend_top).const_mul (8 * π ^ 2)
    refine le_of_tendsto htend ?_
    filter_upwards [Ici_mem_atTop t] with T hT
    have hΦ_le := hΦ_anti ht (lt_of_lt_of_le ht hT) hT
    dsimp only [Φ] at hΦ_le
    linarith [hI_nonneg T (lt_of_lt_of_le ht hT)]
  have h_unif0 := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_euclideanTorusHeatSemigroup hp₀_cd.continuous)
  have h_unif1 := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_euclideanTorusHeatSemigroup hdp₀_cd.continuous)
  have hp_lim0 : ∀ z, Tendsto (fun t ↦ p t z) (𝓝[>] 0) (𝓝 (p₀ z)) := fun z ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ (h_unif0 ε hε).mono fun t ht ↦ by rw [dist_comm]; exact ht z
  have hp'_lim0 : ∀ z, Tendsto (fun t ↦ torusDeriv (p t) z) (𝓝[>] 0) (𝓝 (dp₀ z)) := fun z ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ ((h_unif1 ε hε).and self_mem_nhdsWithin).mono
      fun t ⟨ht, ht0⟩ ↦ by rw [hp'_eq t ht0 z, dist_comm]; exact ht z
  have hH_tend0 : Tendsto H (𝓝[>] 0) (𝓝 (∫ z, p₀ z * Real.log (p₀ z) ∂euclideanTorusHaar 1)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K_ml)
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
        (Real.continuous_mul_log.comp (hp_cd t ht).continuous).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ .of_forall fun z ↦
        hK_ml _ ⟨(hp_pos t ht z).le, (hp_mem t ht z).2⟩)
      (integrable_const K_ml)
      (.of_forall fun z ↦ Real.continuous_mul_log.continuousAt.tendsto.comp (hp_lim0 z))
  have hI_tend0 : Tendsto I (𝓝[>] 0) (𝓝 (∫ z, dp₀ z ^ 2 / p₀ z ∂euclideanTorusHaar 1)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C₁ ^ 2 / m₀)
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
        (((continuous_torusDeriv ((hp_cd t ht).of_le (by simp))).pow 2).div
          (hp_cd t ht).continuous fun z ↦ (hp_pos t ht z).ne').aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ .of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hp_pos t ht z).le)]
        exact div_le_div₀ (sq_nonneg C₁)
          (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hp'_bdd t ht z) 2)
          hm₀_pos (hp_mem t ht z).1)
      (integrable_const _)
      (.of_forall fun z ↦ ((hp'_lim0 z).pow 2).div (hp_lim0 z) (hp₀_pos z).ne')
  have h_final := le_of_tendsto_of_tendsto (hH_tend0.const_mul (8 * π ^ 2)) hI_tend0
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ h_pos_t t ht)
  rw [one_div, inv_mul_eq_div, le_div_iff₀' (by positivity : (0 : ℝ) < 8 * π ^ 2)]
  exact h_final

/-- **Bakry–Gentil–Ledoux 1D torus logarithmic Sobolev inequality**: normalized Haar measure on
`Dynamics.EuclideanTorus 1` satisfies `IsTorusLogSobolev (euclideanTorusHaar 1) (1 / (8 * π ^ 2))`.
-/
theorem isTorusLogSobolev_euclideanTorusHaar_one :
    IsTorusLogSobolev (euclideanTorusHaar 1) (1 / (8 * π ^ 2)) := by
  refine IsTorusLogSobolev.of_smooth fun f hf ↦ ?_
  set M : ℝ := ∫ z, f z ^ 2 ∂euclideanTorusHaar 1
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  have hf2_int : Integrable (fun z ↦ f z ^ 2) (euclideanTorusHaar 1) :=
    integrable_torus_of_continuous (hf.continuous.pow 2)
  rcases hM_nn.eq_or_lt with hM0 | hMpos
  · have hae : (fun z ↦ f z ^ 2) =ᵐ[euclideanTorusHaar 1] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hf2_int).mp hM0.symm
    rw [Measure.entropy_congr_ae hae, show (0 : Dynamics.EuclideanTorus 1 → ℝ) = fun _ ↦ 0 from rfl,
      Measure.entropy_const]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hstep (ε : ℝ) (hε : 0 < ε) :
        (euclideanTorusHaar 1).entropy (fun z ↦ f z ^ 2 + ε ^ 2) ≤
          4 * (1 / (8 * π ^ 2)) * ∫ z, ‖torusGrad f z‖ ^ 2 ∂euclideanTorusHaar 1 := by
      let mε : ℝ := M + ε ^ 2
      have hmε_pos : 0 < mε := by positivity
      let pε : Dynamics.EuclideanTorus 1 → ℝ := fun z ↦ (f z ^ 2 + ε ^ 2) / mε
      have hpε_cd : IsTorusContDiff ∞ pε :=
        ((hf.pow 2).add (isTorusContDiff_const ∞ (ε ^ 2))).div (isTorusContDiff_const ∞ mε)
          fun _ ↦ hmε_pos.ne'
      have hpε_pos : ∀ z, 0 < pε z := fun z ↦ div_pos (by positivity) hmε_pos
      have hpε_mass : ∫ z, pε z ∂euclideanTorusHaar 1 = 1 := by
        rw [integral_div, integral_add hf2_int (integrable_const _)]
        simp [M, mε, div_self hmε_pos.ne']
      have hbgl := bgl_entropy_ineq_of_smooth_pos hpε_cd hpε_pos hpε_mass
      have hpε_ent : (euclideanTorusHaar 1).entropy pε =
          ∫ z, pε z * Real.log (pε z) ∂euclideanTorusHaar 1 := by
        rw [Measure.entropy_def, hpε_mass, Real.log_one, mul_zero, sub_zero]
      have hgrad_pε : ∀ z, torusDeriv pε z ^ 2 / pε z ≤ (4 / mε) * ‖torusGrad f z‖ ^ 2 :=
        fun z ↦ by
          have hd_pε : torusDeriv pε z = 2 * f z * torusDeriv f z / mε := by
            obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk 1 z
            have h1 := hasDerivAt_mk1 (hf.of_le (by simp)) (x.ofLp 0)
            have h2 : HasDerivAt (fun s ↦ pε (mk1 s))
                (2 * f (mk1 (x.ofLp 0)) * torusDeriv f (mk1 (x.ofLp 0)) / mε) (x.ofLp 0) := by
              refine (((h1.pow 2).add_const (ε ^ 2)).div_const mε).congr_deriv ?_
              dsimp only [Pi.pow_apply]; ring
            have hu := (hasDerivAt_mk1 (hpε_cd.of_le (by simp)) (x.ofLp 0)).unique h2
            rwa [mk1_ofLp] at hu
          rw [hd_pε, norm_torusGrad_sq_eq_torusDeriv_sq]
          have hdiv_le : f z ^ 2 / (f z ^ 2 + ε ^ 2) ≤ 1 :=
            (div_le_one (by positivity : 0 < f z ^ 2 + ε ^ 2)).mpr
              (le_add_of_nonneg_right (sq_nonneg ε))
          have hnz : f z ^ 2 + ε ^ 2 ≠ 0 := by positivity
          have heq : (2 * f z * torusDeriv f z / mε) ^ 2 / ((f z ^ 2 + ε ^ 2) / mε) =
              (4 / mε) * (f z ^ 2 / (f z ^ 2 + ε ^ 2)) * torusDeriv f z ^ 2 := by
            field_simp [hmε_pos.ne', hnz]; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (by positivity) hdiv_le) (sq_nonneg _)
      have hfish_le : ∫ z, torusDeriv pε z ^ 2 / pε z ∂euclideanTorusHaar 1 ≤
          (4 / mε) * ∫ z, ‖torusGrad f z‖ ^ 2 ∂euclideanTorusHaar 1 := by
        rw [← integral_const_mul]
        exact integral_mono
          (integrable_torus_of_continuous (((continuous_torusDeriv
            (hpε_cd.of_le (by simp))).pow 2).div hpε_cd.continuous fun z ↦ (hpε_pos z).ne'))
          (integrable_torus_of_continuous
            (((continuous_torusGrad (hf.of_le (by simp))).norm.pow 2).const_mul (4 / mε)))
          hgrad_pε
      have hscale : (fun z ↦ f z ^ 2 + ε ^ 2) = fun z ↦ mε * pε z := funext fun z ↦ by
        dsimp [pε]; rw [mul_div_cancel₀ _ hmε_pos.ne']
      rw [hscale, Measure.entropy_const_mul hmε_pos.le hpε_cd.integrable_euclideanTorusHaar
          (integrable_torus_of_continuous (Real.continuous_mul_log.comp hpε_cd.continuous)),
        hpε_ent]
      calc mε * ∫ z, pε z * Real.log (pε z) ∂euclideanTorusHaar 1
          ≤ mε * ((1 / (8 * π ^ 2)) *
              ∫ z, torusDeriv pε z ^ 2 / pε z ∂euclideanTorusHaar 1) :=
            mul_le_mul_of_nonneg_left hbgl hmε_pos.le
        _ ≤ mε * ((1 / (8 * π ^ 2)) *
              ((4 / mε) * ∫ z, ‖torusGrad f z‖ ^ 2 ∂euclideanTorusHaar 1)) := by gcongr
        _ = 4 * (1 / (8 * π ^ 2)) * ∫ z, ‖torusGrad f z‖ ^ 2 ∂euclideanTorusHaar 1 := by
            field_simp [hmε_pos.ne']
    obtain ⟨Mf, hMf⟩ := isCompact_univ.bddAbove_image (hf.continuous.pow 2).continuousOn
    obtain ⟨Kml, hKml⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Mf + 1)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
    have hlim (z : Dynamics.EuclideanTorus 1) :
        Tendsto (fun ε : ℝ ↦ f z ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (f z ^ 2)) := by
      have hc : Continuous fun ε : ℝ ↦ f z ^ 2 + ε ^ 2 := continuous_const.add (continuous_id.pow 2)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun ε : ℝ ↦ (euclideanTorusHaar 1).entropy (fun z ↦ f z ^ 2 + ε ^ 2))
        (𝓝[>] 0) (𝓝 ((euclideanTorusHaar 1).entropy (fun z ↦ f z ^ 2))) := by
      simp_rw [Measure.entropy_def]
      refine (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Kml)
        (eventually_mem_nhdsWithin.mono fun ε _ ↦
          (Real.continuous_mul_log.comp
            ((hf.continuous.pow 2).add continuous_const)).aestronglyMeasurable)
        (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ .of_forall fun z ↦
          hKml _ ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), by
            have hz : f z ^ 2 ≤ Mf := hMf ⟨z, mem_univ z, rfl⟩
            dsimp only [Pi.add_apply, Pi.pow_apply]; nlinarith [hε.1, hε.2]⟩)
        (integrable_const Kml)
        (.of_forall fun z ↦ Real.continuous_mul_log.continuousAt.tendsto.comp (hlim z))).sub
        (Real.continuous_mul_log.continuousAt.tendsto.comp <|
          tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Mf + 1)
            (eventually_mem_nhdsWithin.mono fun ε _ ↦
              ((hf.continuous.pow 2).add continuous_const).aestronglyMeasurable)
            (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦
              .of_forall fun z ↦ by
                rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
                have hz : f z ^ 2 ≤ Mf := hMf ⟨z, mem_univ z, rfl⟩
                nlinarith [hε.1, hε.2])
            (integrable_const _) (.of_forall hlim))
    exact le_of_tendsto htend (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ hstep ε hε)

end OneDimLSI

/-! ### 3. Tensorization to `Dynamics.EuclideanTorus d` and Holley–Stroock Gibbs Corollary -/

section TensorizationAndGibbs

private noncomputable def torusUnitIso1 : Dynamics.EuclideanTorus 1 ≃ₜ UnitAddCircle :=
  (Dynamics.euclideanTorusHomeomorphUnitAddTorus 1).trans
    (Homeomorph.funUnique (Fin 1) UnitAddCircle)

private lemma torusUnitIso1_mk (x : EuclideanSpace ℝ (Fin 1)) :
    torusUnitIso1 (Dynamics.euclideanTorusMk 1 x) = (x.ofLp 0 : UnitAddCircle) := by
  simp [torusUnitIso1, Dynamics.euclideanTorusHomeomorphUnitAddTorus_mk]

private lemma measurePreserving_torusUnitIso1 :
    MeasurePreserving torusUnitIso1 (euclideanTorusHaar 1) AddCircle.haarAddCircle := by
  have h2 : MeasurePreserving (Homeomorph.funUnique (Fin 1) UnitAddCircle)
      (volume : Measure (UnitAddTorus (Fin 1))) AddCircle.haarAddCircle := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact MeasureTheory.measurePreserving_funUnique AddCircle.haarAddCircle (Fin 1)
  exact h2.comp (measurePreserving_euclideanTorusHomeomorphUnitAddTorus 1)

/-- **Dimension-free torus logarithmic Sobolev inequality**: normalized Haar measure
`euclideanTorusHaar d` satisfies `IsTorusLogSobolev (euclideanTorusHaar d) (1 / (8 * π ^ 2))` for
every dimension `d : ℕ`. -/
theorem isTorusLogSobolev_euclideanTorusHaar (d : ℕ) :
    IsTorusLogSobolev (euclideanTorusHaar d) (1 / (8 * π ^ 2)) := by
  rcases Nat.eq_zero_or_pos d with rfl | _
  · exact isTorusLogSobolev_of_subsingleton (euclideanTorusHaar 0) (1 / (8 * π ^ 2))
  · intro f hf
    let e := Dynamics.euclideanTorusHomeomorphUnitAddTorus d
    let μ : Fin d → Measure UnitAddCircle := fun _ ↦ AddCircle.haarAddCircle
    have hvol : (volume : Measure (UnitAddTorus (Fin d))) = Measure.pi μ :=
      TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
    have hmp : MeasurePreserving e.symm (Measure.pi μ) (euclideanTorusHaar d) := by
      rw [← hvol]; exact measurePreserving_symm_euclideanTorusHomeomorphUnitAddTorus d
    let F : (Fin d → UnitAddCircle) → ℝ := fun u ↦ f (e.symm u)
    have hF_cont : Continuous F := hf.continuous.comp e.symm.continuous
    have hF2 : Integrable (fun u ↦ F u ^ 2) (Measure.pi μ) :=
      (hF_cont.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hF2log : Integrable (fun u ↦ F u ^ 2 * Real.log (F u ^ 2)) (Measure.pi μ) :=
      (Real.continuous_mul_log.comp (hF_cont.pow 2)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hent_eq : (euclideanTorusHaar d).entropy (fun z ↦ f z ^ 2) =
        (Measure.pi μ).entropy (fun u ↦ F u ^ 2) :=
      (hmp.entropy_comp (hf.continuous.pow 2).aestronglyMeasurable
        (Real.continuous_mul_log.comp (hf.continuous.pow 2)).aestronglyMeasurable).symm
    have hslice (i : Fin d) (u : Fin d → UnitAddCircle) :
        (μ i).entropy (fun y ↦ F (Function.update u i y) ^ 2) ≤
          4 * (1 / (8 * π ^ 2)) *
            ∫ y, (torusGrad f (e.symm (Function.update u i y))).ofLp i ^ 2 ∂μ i := by
      let fSlice : Dynamics.EuclideanTorus 1 → ℝ :=
        fun w ↦ F (Function.update u i (torusUnitIso1 w))
      let xᵤ : EuclideanSpace ℝ (Fin d) := Quotient.out (e.symm u)
      have hxᵤ : e (Dynamics.euclideanTorusMk d xᵤ) = u := by
        dsimp [xᵤ]; rw [Dynamics.euclideanTorusMk_apply, QuotientAddGroup.out_eq']
        exact e.apply_symm_apply u
      have hupd_eq (y : EuclideanSpace ℝ (Fin 1)) :
          e.symm (Function.update u i (torusUnitIso1 (Dynamics.euclideanTorusMk 1 y))) =
            Dynamics.euclideanTorusMk d
              (xᵤ + (y.ofLp 0 - xᵤ.ofLp i) • EuclideanSpace.single i 1) := by
        apply e.injective
        rw [e.apply_symm_apply, torusUnitIso1_mk]
        ext j
        have hxᵤj : u j = (xᵤ.ofLp j : UnitAddCircle) := by
          rw [← hxᵤ, Dynamics.euclideanTorusHomeomorphUnitAddTorus_mk]
        rw [map_add, euclideanTorusHomeomorphUnitAddTorus_add, Pi.add_apply, hxᵤ,
          Dynamics.euclideanTorusHomeomorphUnitAddTorus_mk]
        by_cases hij : j = i
        · subst hij; simp [Function.update_self, hxᵤj]
        · simp [hij]
      have hfSlice_lift : fSlice ∘ Dynamics.euclideanTorusMk 1 =
          (f ∘ Dynamics.euclideanTorusMk d) ∘
            (fun y : EuclideanSpace ℝ (Fin 1) ↦
              xᵤ + (y.ofLp 0 - xᵤ.ofLp i) • EuclideanSpace.single i 1) := by
        ext y; simp only [Function.comp_apply, fSlice, F, hupd_eq y]
      have hfSlice_cd : IsTorusContDiff 1 fSlice := by
        rw [isTorusContDiff_iff, hfSlice_lift]
        exact ((isTorusContDiff_iff 1 f).mp hf).comp (contDiff_const.add
          ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).sub
            contDiff_const).smul contDiff_const))
      have hfSlice_grad (w : Dynamics.EuclideanTorus 1) :
          ‖torusGrad fSlice w‖ ^ 2 =
            (torusGrad f (e.symm (Function.update u i (torusUnitIso1 w)))).ofLp i ^ 2 := by
        obtain ⟨y, rfl⟩ := Dynamics.surjective_euclideanTorusMk 1 w
        rw [norm_torusGrad_sq_eq_torusDeriv_sq, torusDeriv_mk, hfSlice_lift]
        let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (EuclideanSpace.single i 1)
        have haff_deriv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) ↦
            xᵤ + (q.ofLp 0 - xᵤ.ofLp i) • EuclideanSpace.single i 1) L y := by
          have hsub : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) ↦ q.ofLp 0 - xᵤ.ofLp i)
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) y :=
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.sub_const _
          simpa [L] using (hsub.smul_const (EuclideanSpace.single i (1 : ℝ))).const_add xᵤ
        have hf_diff := (((isTorusContDiff_iff 1 f).mp hf).differentiable one_ne_zero
          (xᵤ + (y.ofLp 0 - xᵤ.ofLp i) • EuclideanSpace.single i 1)).hasFDerivAt
        rw [(hf_diff.comp y haff_deriv).fderiv, ContinuousLinearMap.comp_apply,
          show L (EuclideanSpace.single 0 1) = EuclideanSpace.single i 1 by simp [L],
          hupd_eq y, ← inner_gradient_left, ← torusGrad_mk,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp
      have hupd_cont : Continuous (Function.update u i : UnitAddCircle → Fin d → UnitAddCircle) :=
        (continuous_update i).comp
          ((continuous_const : Continuous fun _ : UnitAddCircle ↦ u).prodMk continuous_id)
      have hent_s : (μ i).entropy (fun y ↦ F (Function.update u i y) ^ 2) =
          (euclideanTorusHaar 1).entropy (fun w ↦ fSlice w ^ 2) :=
        (measurePreserving_torusUnitIso1.entropy_comp
          ((hF_cont.comp hupd_cont).pow 2).aestronglyMeasurable
          (Real.continuous_mul_log.comp
            ((hF_cont.comp hupd_cont).pow 2)).aestronglyMeasurable).symm
      have hint_s :
          ∫ w, ‖torusGrad fSlice w‖ ^ 2 ∂euclideanTorusHaar 1 =
            ∫ y, (torusGrad f (e.symm (Function.update u i y))).ofLp i ^ 2 ∂μ i := by
        simp_rw [hfSlice_grad]
        exact measurePreserving_torusUnitIso1.integral_comp'
          (f := torusUnitIso1.toMeasurableEquiv)
          (fun y ↦ (torusGrad f (e.symm (Function.update u i y))).ofLp i ^ 2)
      rw [hent_s, ← hint_s]
      exact isTorusLogSobolev_euclideanTorusHaar_one fSlice hfSlice_cd
    have hgrad_coord_int (i : Fin d) :
        Integrable (fun u : Fin d → UnitAddCircle ↦
          (torusGrad f (e.symm u)).ofLp i ^ 2) (Measure.pi μ) :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_torusGrad hf)).comp
        e.symm.continuous).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hsum_step (i : Fin d) :
        ∫ u, (μ i).entropy (fun y ↦ F (Function.update u i y) ^ 2) ∂Measure.pi μ ≤
          4 * (1 / (8 * π ^ 2)) *
            ∫ z, (torusGrad f z).ofLp i ^ 2 ∂euclideanTorusHaar d := by
      have hLHS_int : Integrable (fun u ↦ (μ i).entropy (fun y ↦ F (Function.update u i y) ^ 2))
          (Measure.pi μ) :=
        Measure.integrable_entropy_update_pi μ (fun _ ↦ sq_nonneg _) hF2 hF2log i
      have hmp_upd := TauCeti.measurePreserving_update_prod_pi μ i
      have hRHS_int : Integrable (fun u ↦ 4 * (1 / (8 * π ^ 2)) *
          ∫ y, (torusGrad f (e.symm (Function.update u i y))).ofLp i ^ 2 ∂μ i) (Measure.pi μ) :=
        ((hmp_upd.integrable_comp_of_integrable (hgrad_coord_int i)).integral_prod_left).const_mul _
      calc ∫ u, (μ i).entropy (fun y ↦ F (Function.update u i y) ^ 2) ∂Measure.pi μ
          ≤ ∫ u, 4 * (1 / (8 * π ^ 2)) *
              ∫ y, (torusGrad f (e.symm (Function.update u i y))).ofLp i ^ 2 ∂μ i
                ∂Measure.pi μ := integral_mono hLHS_int hRHS_int (hslice i)
        _ = 4 * (1 / (8 * π ^ 2)) *
              ∫ u, ∫ y, (torusGrad f (e.symm (Function.update u i y))).ofLp i ^ 2 ∂μ i
                ∂Measure.pi μ := integral_const_mul _ _
        _ = 4 * (1 / (8 * π ^ 2)) *
              ∫ u, (torusGrad f (e.symm u)).ofLp i ^ 2 ∂Measure.pi μ := by
            rw [TauCeti.integral_integral_update_pi μ i (hgrad_coord_int i)]
        _ = 4 * (1 / (8 * π ^ 2)) *
              ∫ z, (torusGrad f z).ofLp i ^ 2 ∂euclideanTorusHaar d := by
            congr 1
            exact hmp.integral_comp' (f := e.symm.toMeasurableEquiv)
              (fun z ↦ (torusGrad f z).ofLp i ^ 2)
    have hgrad_z_int (i : Fin d) :
        Integrable (fun z ↦ (torusGrad f z).ofLp i ^ 2) (euclideanTorusHaar d) :=
      integrable_torus_of_continuous
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_torusGrad hf)).pow 2)
    calc (euclideanTorusHaar d).entropy (fun z ↦ f z ^ 2)
        = (Measure.pi μ).entropy (fun u ↦ F u ^ 2) := hent_eq
      _ ≤ ∑ i : Fin d, ∫ u, (μ i).entropy (fun y ↦ F (Function.update u i y) ^ 2) ∂Measure.pi μ :=
          Measure.entropy_pi_le μ (fun _ ↦ sq_nonneg _) hF2 hF2log
      _ ≤ ∑ i : Fin d, 4 * (1 / (8 * π ^ 2)) *
            ∫ z, (torusGrad f z).ofLp i ^ 2 ∂euclideanTorusHaar d :=
          Finset.sum_le_sum fun i _ ↦ hsum_step i
      _ = 4 * (1 / (8 * π ^ 2)) *
            ∑ i : Fin d, ∫ z, (torusGrad f z).ofLp i ^ 2 ∂euclideanTorusHaar d :=
          (Finset.mul_sum _ _ _).symm
      _ = 4 * (1 / (8 * π ^ 2)) * ∫ z, ‖torusGrad f z‖ ^ 2 ∂euclideanTorusHaar d := by
          congr 1
          rw [← integral_finsetSum Finset.univ fun i _ ↦ hgrad_z_int i]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          dsimp only; rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- **KL divergence–Fisher information bound on `Dynamics.EuclideanTorus d`**: for every
probability measure `ν = p · euclideanTorusHaar d` with continuous positive density `p` and weak
gradient `HasTorusWeakGrad p g`,
`klDiv ν (euclideanTorusHaar d) ≤ ENNReal.ofReal ((1 / (8 * π ^ 2)) * ∫ ‖g‖² / p dHaar)`. -/
theorem klDiv_le_euclideanTorusHaar {d : ℕ} {ν : Measure (Dynamics.EuclideanTorus d)}
    [IsProbabilityMeasure ν] {p : Dynamics.EuclideanTorus d → ℝ}
    {g : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)}
    (hν : ν = (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (p z))
    (hp_cont : Continuous p) (hp_pos : ∀ z, 0 < p z) (hpg : HasTorusWeakGrad p g) :
    InformationTheory.klDiv ν (euclideanTorusHaar d) ≤
      ENNReal.ofReal ((1 / (8 * π ^ 2)) * ∫ z, ‖g z‖ ^ 2 / p z ∂euclideanTorusHaar d) := by
  have hhaar : euclideanTorusHaar d =
      (euclideanTorusHaar d).withDensity fun _ ↦ ENNReal.ofReal 1 := by simp
  have hkl := (isTorusLogSobolev_euclideanTorusHaar d).klDiv_le_of_hasTorusWeakGrad
    hhaar (isTorusContDiff_const 1 1) (fun _ ↦ zero_lt_one) hν hp_cont hp_pos hpg
  have hlog1 : Real.log ∘ (fun _ : Dynamics.EuclideanTorus d ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    ext _; simp
  refine hkl.trans_eq ?_
  congr 2; refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [hlog1, torusGrad_const, sub_zero, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (hp_pos z).le), mul_pow, inv_pow]
  field_simp [(hp_pos z).ne']

/-- **KL divergence–Fisher information bound on `Dynamics.EuclideanTorus 1`**: for every
probability measure `ν = p · euclideanTorusHaar 1` with continuous positive density `p` and weak
gradient `HasTorusWeakGrad p g`,
`klDiv ν (euclideanTorusHaar 1) ≤ ENNReal.ofReal ((1 / (8 * π ^ 2)) * ∫ ‖g‖² / p dHaar)`. -/
theorem klDiv_le_euclideanTorusHaar_one {ν : Measure (Dynamics.EuclideanTorus 1)}
    [IsProbabilityMeasure ν] {p : Dynamics.EuclideanTorus 1 → ℝ}
    {g : Dynamics.EuclideanTorus 1 → EuclideanSpace ℝ (Fin 1)}
    (hν : ν = (euclideanTorusHaar 1).withDensity fun z ↦ ENNReal.ofReal (p z))
    (hp_cont : Continuous p) (hp_pos : ∀ z, 0 < p z) (hpg : HasTorusWeakGrad p g) :
    InformationTheory.klDiv ν (euclideanTorusHaar 1) ≤
      ENNReal.ofReal ((1 / (8 * π ^ 2)) * ∫ z, ‖g z‖ ^ 2 / p z ∂euclideanTorusHaar 1) :=
  klDiv_le_euclideanTorusHaar hν hp_cont hp_pos hpg

/-- **Holley–Stroock Gibbs LSI on `Dynamics.EuclideanTorus d`**: if `V` is measurable and
`V z ∈ Set.Icc a b` almost everywhere under `euclideanTorusHaar d`, then
`(euclideanTorusHaar d).tilted V` satisfies `IsTorusLogSobolev` with constant
`Real.exp (b - a) / (8 * π ^ 2)`. -/
theorem isTorusLogSobolev_tilted_euclideanTorusHaar (d : ℕ)
    {V : Dynamics.EuclideanTorus d → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V (euclideanTorusHaar d))
    (hV : ∀ᵐ z ∂euclideanTorusHaar d, V z ∈ Icc a b) :
    IsTorusLogSobolev ((euclideanTorusHaar d).tilted V) (Real.exp (b - a) / (8 * π ^ 2)) := by
  simpa only [mul_one_div] using
    (isTorusLogSobolev_euclideanTorusHaar d).tilted (by positivity) hVm hV

/-- **Bounded-potential Gibbs LSI on `Dynamics.EuclideanTorus d`**: if `|V z| ≤ M` almost
everywhere under `euclideanTorusHaar d`, then `(euclideanTorusHaar d).tilted V` satisfies
`IsTorusLogSobolev` with constant `Real.exp (2 * M) / (8 * π ^ 2)`. -/
theorem isTorusLogSobolev_tilted_euclideanTorusHaar_of_norm_le (d : ℕ)
    {V : Dynamics.EuclideanTorus d → ℝ} {M : ℝ}
    (hVm : AEStronglyMeasurable V (euclideanTorusHaar d))
    (hV : ∀ᵐ z ∂euclideanTorusHaar d, |V z| ≤ M) :
    IsTorusLogSobolev ((euclideanTorusHaar d).tilted V) (Real.exp (2 * M) / (8 * π ^ 2)) := by
  have hmem : ∀ᵐ z ∂euclideanTorusHaar d, V z ∈ Icc (-M) M := hV.mono fun z hz ↦ abs_le.mp hz
  simpa [sub_neg_eq_add, two_mul] using isTorusLogSobolev_tilted_euclideanTorusHaar d hVm hmem

end TensorizationAndGibbs

/-! ### 4. Sharpness Witnesses for Torus Poincaré and Log-Sobolev Constants -/

section SharpnessWitnesses

/-- The fundamental Fourier cosine mode `cosMode d` has zero mean under
`euclideanTorusHaar (d + 1)`. -/
theorem integral_cosMode_eq_zero (d : ℕ) :
    ∫ z, cosMode d z ∂euclideanTorusHaar (d + 1) = 0 := by
  have hlap :=
    integral_euclideanTorusLaplacian_eq_zero ((isTorusContDiff_cosMode d).of_le (by simp))
  simp_rw [euclideanTorusLaplacian_cosMode, integral_const_mul] at hlap
  exact (mul_eq_zero.mp hlap).resolve_left (neg_ne_zero.mpr (by positivity))

private lemma integral_cosMode_sq_eq_half (d : ℕ) :
    ∫ z, cosMode d z ^ 2 ∂euclideanTorusHaar (d + 1) = 1 / 2 := by
  let q : Dynamics.EuclideanTorus (d + 1) :=
    Dynamics.euclideanTorusMk (d + 1) ((1 / 4 : ℝ) • EuclideanSpace.single 0 1)
  have hsum_one : ∀ z : Dynamics.EuclideanTorus (d + 1),
      cosMode d z ^ 2 + cosMode d (z + q) ^ 2 = 1 := fun z ↦ by
    obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk (d + 1) z
    have hzq : Dynamics.euclideanTorusMk (d + 1) x + q =
        Dynamics.euclideanTorusMk (d + 1) (x + (1 / 4 : ℝ) • EuclideanSpace.single 0 1) := by
      dsimp only [q]; rw [← map_add]
    rw [hzq, cosMode_mk, cosMode_mk]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      ↓reduceIte, mul_one]
    rw [show 2 * π * (x.ofLp 0 + 1 / 4) = 2 * π * x.ofLp 0 + π / 2 by ring,
      Real.cos_add_pi_div_two, neg_sq]
    exact Real.cos_sq_add_sin_sq _
  have hc2 : Integrable (fun z ↦ cosMode d (z + q) ^ 2) (euclideanTorusHaar (d + 1)) :=
    integrable_torus_of_continuous (((isTorusContDiff_cosMode d).comp_add_right q).continuous.pow 2)
  have hadd := integral_add
    (integrable_torus_of_continuous ((isTorusContDiff_cosMode d).continuous.pow 2)) hc2
  dsimp only [Pi.add_apply, Pi.pow_apply] at hadd
  simp_rw [hsum_one] at hadd
  rw [integral_add_right_euclideanTorusHaar (d + 1) (fun z ↦ cosMode d z ^ 2) q] at hadd
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hadd
  linarith

/-- The fundamental Fourier cosine mode `cosMode d` has variance `1 / 2` under
`euclideanTorusHaar (d + 1)`. -/
theorem variance_cosMode_eq_half (d : ℕ) :
    variance (cosMode d) (euclideanTorusHaar (d + 1)) = 1 / 2 := by
  rw [variance_eq_integral (isTorusContDiff_cosMode d).continuous.aemeasurable,
    integral_cosMode_eq_zero]
  simp only [sub_zero]
  exact integral_cosMode_sq_eq_half d

/-- The fundamental Fourier cosine mode `cosMode d` has gradient Dirichlet energy `2 * π ^ 2`
under `euclideanTorusHaar (d + 1)`, saturating the torus Poincaré inequality. -/
theorem integral_norm_torusGrad_cosMode_sq_eq (d : ℕ) :
    ∫ z, ‖torusGrad (cosMode d) z‖ ^ 2 ∂euclideanTorusHaar (d + 1) = 2 * π ^ 2 := by
  have hgreen := integral_mul_euclideanTorusLaplacian_eq_neg_integral_inner_torusGrad
    ((isTorusContDiff_cosMode d).of_le (by simp)) ((isTorusContDiff_cosMode d).of_le (by simp))
  simp_rw [real_inner_self_eq_norm_sq, euclideanTorusLaplacian_cosMode,
    show ∀ z, cosMode d z * (-(2 * π) ^ 2 * cosMode d z) = -(2 * π) ^ 2 * cosMode d z ^ 2 from
      fun z ↦ by ring,
    integral_const_mul, integral_cosMode_sq_eq_half] at hgreen
  linarith

private lemma monotoneOn_Icc_of_deriv {F F' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ u ∈ Icc a b, HasDerivAt F (F' u) u) (hnn : ∀ u ∈ Ioo a b, 0 ≤ F' u) :
    MonotoneOn F (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by
      rw [interior_Icc] at hu; rw [(hderiv u (Ioo_subset_Icc_self hu)).deriv]; exact hnn u hu

private lemma antitoneOn_Icc_of_deriv {F F' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ u ∈ Icc a b, HasDerivAt F (F' u) u) (hnp : ∀ u ∈ Ioo a b, F' u ≤ 0) :
    AntitoneOn F (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by
      rw [interior_Icc] at hu; rw [(hderiv u (Ioo_subset_Icc_self hu)).deriv]; exact hnp u hu

private lemma taylor_lower_sq_mul_log {r : ℝ} (hr : r ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    2 * r + 3 * r ^ 2 - 4 / 3 * |r| ^ 3 ≤ (1 + r) ^ 2 * Real.log ((1 + r) ^ 2) := by
  rw [show (1 + r) ^ 2 * Real.log ((1 + r) ^ 2) = 2 * (1 + r) ^ 2 * Real.log (1 + r) by
    rw [Real.log_pow]; push_cast; ring]
  let D : ℝ → ℝ := fun u ↦ 2 * (1 + u) ^ 2 * Real.log (1 + u) - (2 * u + 3 * u ^ 2)
  let D' : ℝ → ℝ := fun u ↦ 4 * (1 + u) * Real.log (1 + u) - 4 * u
  let D'' : ℝ → ℝ := fun u ↦ 4 * Real.log (1 + u)
  have hD_deriv {u : ℝ} (hu : 0 < 1 + u) : HasDerivAt D (D' u) u := by
    have h1 : HasDerivAt (fun x ↦ 2 * (1 + x) ^ 2) (4 * (1 + u)) u :=
      (((hasDerivAt_id u).const_add 1).pow 2 |>.const_mul 2).congr_deriv
        (by dsimp only [Pi.pow_apply, id_eq]; ring)
    have h2 : HasDerivAt (fun x ↦ Real.log (1 + x)) ((1 + u)⁻¹) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log hu.ne'
    have h3 : HasDerivAt (fun x ↦ 2 * x + 3 * x ^ 2) (2 + 6 * u) u :=
      (((hasDerivAt_id u).const_mul 2).add (((hasDerivAt_id u).pow 2).const_mul 3)).congr_deriv
        (by simp; ring)
    refine ((h1.mul h2).sub h3).congr_deriv ?_; dsimp only [D']; field_simp [hu.ne']; ring
  have hD'_deriv {u : ℝ} (hu : 0 < 1 + u) : HasDerivAt D' (D'' u) u := by
    have h1 : HasDerivAt (fun x ↦ 4 * (1 + x)) 4 u := by
      simpa using ((hasDerivAt_id u).const_add 1).const_mul 4
    have h2 : HasDerivAt (fun x ↦ Real.log (1 + x)) ((1 + u)⁻¹) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log hu.ne'
    refine ((h1.mul h2).sub (by simpa using (hasDerivAt_id u).const_mul 4)).congr_deriv ?_
    dsimp only [D'']; field_simp [hu.ne']; ring
  rcases le_total 0 r with hr0 | hr0
  · have hD'_nn : ∀ u ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ D' u := fun u hu ↦ by
      have hm := monotoneOn_Icc_of_deriv (a := 0) (b := 1 / 2)
        (fun v hv ↦ hD'_deriv (by linarith [hv.1]))
        fun v hv ↦ mul_nonneg zero_le_four (Real.log_nonneg (by linarith [hv.1]))
      simpa [D'] using hm (left_mem_Icc.mpr (by norm_num)) hu hu.1
    have hD_nn : 0 ≤ D r := by
      have hm := monotoneOn_Icc_of_deriv (a := 0) (b := 1 / 2)
        (fun v hv ↦ hD_deriv (by linarith [hv.1])) fun v hv ↦ hD'_nn v (Ioo_subset_Icc_self hv)
      simpa [D] using hm (left_mem_Icc.mpr (by norm_num)) ⟨hr0, hr.2⟩ hr0
    have h3nn : 0 ≤ 4 / 3 * |r| ^ 3 := by positivity
    dsimp only [D] at hD_nn; linarith
  · let H' : ℝ → ℝ := fun u ↦ D' u - 4 * u ^ 2
    let H : ℝ → ℝ := fun u ↦ D u - 4 / 3 * u ^ 3
    have hH'_deriv {u : ℝ} (hu : 0 < 1 + u) : HasDerivAt H' (D'' u - 8 * u) u :=
      (hD'_deriv hu).sub ((((hasDerivAt_id u).pow 2).const_mul 4).congr_deriv (by simp; ring))
    have hH_deriv {u : ℝ} (hu : 0 < 1 + u) : HasDerivAt H (H' u) u :=
      (hD_deriv hu).sub ((((hasDerivAt_id u).pow 3).const_mul (4 / 3)).congr_deriv (by simp; ring))
    have hH''_nn : ∀ u ∈ Ioo (-1 / 2 : ℝ) 0, 0 ≤ D'' u - 8 * u := fun u hu ↦ by
      have hu_pos : 0 < 1 + u := by linarith [hu.1]
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
      rw [Real.log_inv] at hlog
      have hbound : (1 + u)⁻¹ - 1 ≤ -2 * u := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hu_pos]; nlinarith [hu.1, hu.2]
      dsimp only [D'']; linarith
    have hH'_np : ∀ u ∈ Icc (-1 / 2 : ℝ) 0, H' u ≤ 0 := fun u hu ↦ by
      have hm := monotoneOn_Icc_of_deriv (a := -1 / 2) (b := 0)
        (fun v hv ↦ hH'_deriv (by linarith [hv.1])) hH''_nn
      simpa [H', D'] using hm hu (right_mem_Icc.mpr (by norm_num)) hu.2
    have hH_nn : 0 ≤ H r := by
      have ha := antitoneOn_Icc_of_deriv (a := -1 / 2) (b := 0)
        (fun v hv ↦ hH_deriv (by linarith [hv.1])) fun v hv ↦ hH'_np v (Ioo_subset_Icc_self hv)
      simpa [H, D] using ha ⟨hr.1, hr0⟩ (right_mem_Icc.mpr (by norm_num)) hr0
    rw [abs_of_nonpos hr0]; dsimp only [H, D] at hH_nn; linarith

/-- **Sharpness of `1 / (8 * π ^ 2)`**: for every `d : ℕ` and `κ < 1 / (8 * π ^ 2)`,
`euclideanTorusHaar (d + 1)` fails `IsTorusLogSobolev (euclideanTorusHaar (d + 1)) κ`. -/
theorem not_isTorusLogSobolev_euclideanTorusHaar_lt (d : ℕ) {κ : ℝ} (hκ : κ < 1 / (8 * π ^ 2)) :
    ¬ IsTorusLogSobolev (euclideanTorusHaar (d + 1)) κ := by
  intro hLSI
  let ε : ℝ := min (1 / 4) ((1 - 8 * π ^ 2 * κ) / 4)
  have h1_gt : 8 * π ^ 2 * κ < 1 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * π ^ 2), mul_comm] at hκ; exact hκ
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le2 : ε ≤ (1 - 8 * π ^ 2 * κ) / 4 := min_le_right _ _
  let g := cosMode d
  let f : Dynamics.EuclideanTorus (d + 1) → ℝ := fun z ↦ 1 + ε * g z
  have hf_cd : IsTorusContDiff 1 f :=
    ((isTorusContDiff_const ∞ 1).add ((isTorusContDiff_cosMode d).const_smul ε)).of_le (by simp)
  have hg_abs : ∀ z, |g z| ≤ 1 := fun z ↦ by
    obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk (d + 1) z
    rw [show g (Dynamics.euclideanTorusMk (d + 1) x) =
        cosMode d (Dynamics.euclideanTorusMk (d + 1) x) from rfl, cosMode_mk]
    exact Real.abs_cos_le_one _
  have hg_int : Integrable g (euclideanTorusHaar (d + 1)) :=
    (isTorusContDiff_cosMode d).integrable_euclideanTorusHaar
  have hg2_int : Integrable (fun z ↦ g z ^ 2) (euclideanTorusHaar (d + 1)) :=
    integrable_torus_of_continuous ((isTorusContDiff_cosMode d).continuous.pow 2)
  have hf2log_int : Integrable (fun z ↦ f z ^ 2 * Real.log (f z ^ 2))
      (euclideanTorusHaar (d + 1)) :=
    integrable_torus_of_continuous (Real.continuous_mul_log.comp (hf_cd.continuous.pow 2))
  have hf2_mean : ∫ z, f z ^ 2 ∂euclideanTorusHaar (d + 1) = 1 + ε ^ 2 / 2 := by
    have hadd1 := integral_add ((integrable_const (1 : ℝ)).add (hg_int.const_mul (2 * ε)))
      (hg2_int.const_mul (ε ^ 2))
    have hadd2 := integral_add (integrable_const (1 : ℝ)) (hg_int.const_mul (2 * ε))
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [show (fun z ↦ f z ^ 2) = fun z ↦ ((1 : ℝ) + 2 * ε * g z) + ε ^ 2 * g z ^ 2 from
        funext fun z ↦ by dsimp [f]; ring,
      hadd1, hadd2, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_const_mul, integral_cosMode_eq_zero,
      integral_cosMode_sq_eq_half]
    ring
  have htaylor : ∀ z, (2 * ε * g z + 3 * ε ^ 2 * g z ^ 2) - 4 / 3 * ε ^ 3 ≤
      f z ^ 2 * Real.log (f z ^ 2) := fun z ↦ by
    have hmem : ε * g z ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      have habs : |ε * g z| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hε_pos]; nlinarith [hg_abs z]
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    have hcube : |ε * g z| ^ 3 ≤ ε ^ 3 := by
      rw [abs_mul, abs_of_pos hε_pos]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hε_pos.le (hg_abs z)) 3
    have htl := taylor_lower_sq_mul_log hmem
    dsimp [f]; nlinarith [htl]
  have hint_lb : 3 / 2 * ε ^ 2 - 4 / 3 * ε ^ 3 ≤
      ∫ z, f z ^ 2 * Real.log (f z ^ 2) ∂euclideanTorusHaar (d + 1) := by
    have hmono := integral_mono
      (((hg_int.const_mul (2 * ε)).add (hg2_int.const_mul (3 * ε ^ 2))).sub (integrable_const _))
      hf2log_int htaylor
    have hsub1 := integral_sub ((hg_int.const_mul (2 * ε)).add (hg2_int.const_mul (3 * ε ^ 2)))
      (integrable_const (4 / 3 * ε ^ 3))
    have hadd1 := integral_add (hg_int.const_mul (2 * ε)) (hg2_int.const_mul (3 * ε ^ 2))
    dsimp only [Pi.sub_apply, Pi.add_apply] at hmono hsub1 hadd1
    rw [hsub1, hadd1, integral_const_mul, integral_const_mul, integral_cosMode_eq_zero,
      integral_cosMode_sq_eq_half, integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
    linarith
  have hmean_ub : (1 + ε ^ 2 / 2) * Real.log (1 + ε ^ 2 / 2) ≤ ε ^ 2 / 2 + ε ^ 4 / 4 := by
    have hpos : 0 < 1 + ε ^ 2 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hpos.le]
  have hent_lb : ε ^ 2 - 4 / 3 * ε ^ 3 - ε ^ 4 / 4 ≤
      (euclideanTorusHaar (d + 1)).entropy (fun z ↦ f z ^ 2) := by
    rw [Measure.entropy_def, hf2_mean]; linarith
  have hgrad_f : ∀ z, torusGrad f z = ε • torusGrad g z := fun z ↦ by
    have heq := torusGrad_add (isTorusContDiff_const 1 1)
      (((isTorusContDiff_cosMode d).of_le (by simp)).const_smul ε) z
    simpa [f, torusGrad_const, torusGrad_const_smul] using heq
  have hrhs_eq : 4 * κ * ∫ z, ‖torusGrad f z‖ ^ 2 ∂euclideanTorusHaar (d + 1) =
      (8 * π ^ 2 * κ) * ε ^ 2 := by
    rw [show (fun z ↦ ‖torusGrad f z‖ ^ 2) = fun z ↦ ε ^ 2 * ‖torusGrad g z‖ ^ 2 from
        funext fun z ↦ by rw [hgrad_f z, norm_smul, Real.norm_of_nonneg hε_pos.le, mul_pow],
      integral_const_mul, integral_norm_torusGrad_cosMode_sq_eq]
    ring
  have hlsi := hLSI f hf_cd
  rw [hrhs_eq] at hlsi
  have hcontra : ε ^ 2 - 4 / 3 * ε ^ 3 - ε ^ 4 / 4 ≤ (8 * π ^ 2 * κ) * ε ^ 2 :=
    hent_lb.trans hlsi
  have hdiv : 1 - 4 / 3 * ε - ε ^ 2 / 4 ≤ 8 * π ^ 2 * κ := by
    have hfactor : (8 * π ^ 2 * κ) * ε ^ 2 - (ε ^ 2 - 4 / 3 * ε ^ 3 - ε ^ 4 / 4) =
        ε ^ 2 * (8 * π ^ 2 * κ - (1 - 4 / 3 * ε - ε ^ 2 / 4)) := by ring
    nlinarith [hcontra, hfactor, sq_pos_of_pos hε_pos]
  have h1 : 4 / 3 * ε + ε ^ 2 / 4 ≤ (3 / 2 : ℝ) * ε := by nlinarith
  linarith

end SharpnessWitnesses

end PaperLib.ProbabilityTheory
