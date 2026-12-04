module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.WeakDerivative
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-!
# Shifted-Laplacian Helmholtz Decomposition on $\mathbb{R}^3$ via Fourier Multipliers

This module establishes a global $W^{1,2}(\mathbb{R}^3)$ shifted-Laplacian Helmholtz splitting for
real square-integrable vector fields $(u, w)$ on a measurable set $\Omega \subseteq \mathbb{R}^3$
whose zero extensions satisfy the distributional curl relation $\nabla \times (\mathbf{1}_\Omega u)
= \mathbf{1}_\Omega w$ on $\mathbb{R}^3$.

Concretely, using bounded $L^2(\mathbb{R}^3; \mathbb{C})$ Fourier multipliers associated with the
resolvent $(1 - \Delta)^{-1}$ of the shifted Laplacian (symbol $((2\pi)^2 \|\xi\|^2 + 1)^{-1}$),
we construct $p \in W^{1,2}(\mathbb{R}^3)$ and $z_0, z_1, z_2 \in W^{1,2}(\mathbb{R}^3)$ with
$$\|p\|_{W^{1,2}(\mathbb{R}^3)} \le 12 \|u\|_{L^2(\Omega)}, \qquad
  \|z_j\|_{W^{1,2}(\mathbb{R}^3)} \le 8 (\|u\|_{L^2(\Omega)} + \|w\|_{L^2(\Omega)}),$$
and $\mathbf{1}_\Omega u = z + \nabla p$ almost everywhere on $\mathbb{R}^3$.

## Main declarations

* `MeasureTheory.exists_shiftedHelmholtz_of_realH0Curl`: global $W^{1,2}(\mathbb{R}^3)$
  shifted-Laplacian Helmholtz decomposition for zero-extended real $\mathbf{H}_0(\mathrm{curl},
  \Omega)$ fields.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal FourierTransform InnerProductSpace LineDeriv SchwartzMap

section BoundedFourierMultipliers

/-- Bounded $L^2(\mathbb{R}^3; \mathbb{C})$ Fourier multiplier $f \mapsto \mathcal{F}^{-1}(g
\cdot \mathcal{F} f)$ for a symbol $g \in L^\infty(\mathbb{R}^3; \mathbb{C})$. -/
private def l2FourierMul (g : Euclid3 → ℂ) (hg : MemLp g ∞ (volume : Measure Euclid3))
    (f : Lp ℂ 2 (volume : Measure Euclid3)) : Lp ℂ 2 (volume : Measure Euclid3) :=
  𝓕⁻ ((hg.toLp g) • 𝓕 f)

private lemma norm_l2FourierMul_le {g : Euclid3 → ℂ}
    (hg : MemLp g ∞ (volume : Measure Euclid3)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ ξ : Euclid3, ‖g ξ‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure Euclid3)) :
    ‖l2FourierMul g hg f‖ ≤ C * ‖f‖ := by
  have hinv :
      ‖(l2FourierMul g hg f : Lp ℂ 2 (volume : Measure Euclid3))‖ = ‖(hg.toLp g) • 𝓕 f‖ :=
    (Lp.fourierTransformₗᵢ Euclid3 ℂ).symm.norm_map _
  rw [hinv]
  let fhat : Lp ℂ 2 (volume : Measure Euclid3) := 𝓕 f
  have hle : ‖((hg.toLp g) • fhat : Lp ℂ 2 (volume : Measure Euclid3))‖ ≤
      ‖(C : ℂ) • fhat‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hg.toLp g) fhat, hg.coeFn_toLp,
      Lp.coeFn_smul (C : ℂ) fhat] with ξ h1 h2 h3
    rw [h1, h3]
    change ‖((hg.toLp g : Euclid3 → ℂ) ξ) * fhat ξ‖ ≤ ‖(C : ℂ) * fhat ξ‖
    rw [h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hbound ξ) (norm_nonneg _)
  refine hle.trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
  simp [fhat]

private lemma toTemperedDistribution_l2FourierMul {g : Euclid3 → ℂ}
    (hg_tg : g.HasTemperateGrowth) (hg : MemLp g ∞ (volume : Measure Euclid3))
    (f : Lp ℂ 2 (volume : Measure Euclid3)) :
    ((l2FourierMul g hg f : Lp ℂ 2 (volume : Measure Euclid3)) : 𝓢'(Euclid3, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ g (f : 𝓢'(Euclid3, ℂ)) := by
  rw [l2FourierMul, ← Lp.fourierInv_toTemperedDistribution_eq,
    Lp.toTemperedDistribution_smul_eq hg_tg hg, ← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourierMultiplierCLM_apply]

end BoundedFourierMultipliers

section ShiftedLaplacianSymbols

private def denomSym (ξ : Euclid3) : ℝ :=
  (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + 1

private lemma one_le_denomSym (ξ : Euclid3) : 1 ≤ denomSym ξ := by
  dsimp [denomSym]
  nlinarith [sq_nonneg (2 * Real.pi), sq_nonneg ‖ξ‖]

private lemma denomSym_pos (ξ : Euclid3) : 0 < denomSym ξ :=
  lt_of_lt_of_le zero_lt_one (one_le_denomSym ξ)

private def alphaSym (j : Fin 3) (ξ : Euclid3) : ℂ :=
  (2 * Real.pi * Complex.I) * (ξ j : ℂ)

private def resolventSym (ξ : Euclid3) : ℂ :=
  (((denomSym ξ)⁻¹ : ℝ) : ℂ)

private def firstOrderSym (j : Fin 3) (ξ : Euclid3) : ℂ :=
  alphaSym j ξ * resolventSym ξ

private def secondOrderSym (j k : Fin 3) (ξ : Euclid3) : ℂ :=
  alphaSym j ξ * alphaSym k ξ * resolventSym ξ

private lemma alphaSym_eq_inner (j : Fin 3) :
    alphaSym j = (2 * Real.pi * Complex.I) •
      (fun ξ : Euclid3 ↦ ((inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)) := by
  ext ξ
  simp [alphaSym, EuclideanSpace.inner_single_right]

private lemma alphaSym_hasTemperateGrowth (j : Fin 3) : (alphaSym j).HasTemperateGrowth := by
  rw [alphaSym_eq_inner j]
  fun_prop

private lemma resolventSym_hasTemperateGrowth : resolventSym.HasTemperateGrowth := by
  have h := TauCeti.hasTemperateGrowth_inv_mul_norm_sq_add (E := Euclid3) (a := (2 * Real.pi) ^ 2)
    (by positivity) zero_lt_one
  change (fun ξ : Euclid3 ↦ ((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ)).HasTemperateGrowth
  fun_prop

private lemma firstOrderSym_hasTemperateGrowth (j : Fin 3) :
    (firstOrderSym j).HasTemperateGrowth :=
  (alphaSym_hasTemperateGrowth j).mul resolventSym_hasTemperateGrowth

private lemma secondOrderSym_hasTemperateGrowth (j k : Fin 3) :
    (secondOrderSym j k).HasTemperateGrowth :=
  ((alphaSym_hasTemperateGrowth j).mul (alphaSym_hasTemperateGrowth k)).mul
    resolventSym_hasTemperateGrowth

private lemma norm_resolventSym_le_one (ξ : Euclid3) : ‖resolventSym ξ‖ ≤ 1 := by
  have hd : 1 ≤ denomSym ξ := one_le_denomSym ξ
  have hpos : 0 < denomSym ξ := denomSym_pos ξ
  rw [resolventSym, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact inv_le_one_of_one_le₀ hd

private lemma norm_alphaSym_le (j : Fin 3) (ξ : Euclid3) :
    ‖alphaSym j ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by
  have hcoord : ‖ξ j‖ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ j
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  rw [alphaSym, norm_mul, norm_mul, Complex.norm_I, mul_one,
    show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg h2pi, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left hcoord h2pi

private lemma norm_firstOrderSym_le_one (j : Fin 3) (ξ : Euclid3) :
    ‖firstOrderSym j ξ‖ ≤ 1 := by
  have hpos : 0 < denomSym ξ := denomSym_pos ξ
  rw [firstOrderSym, norm_mul, resolventSym, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← div_eq_mul_inv, div_le_one hpos]
  have hα := norm_alphaSym_le j ξ
  have hsq : 0 ≤ (2 * Real.pi * ‖ξ‖ - 1) ^ 2 := sq_nonneg _
  dsimp [denomSym]
  nlinarith

private lemma norm_secondOrderSym_le_one (j k : Fin 3) (ξ : Euclid3) :
    ‖secondOrderSym j k ξ‖ ≤ 1 := by
  have hpos : 0 < denomSym ξ := denomSym_pos ξ
  rw [secondOrderSym, norm_mul, norm_mul, resolventSym, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← div_eq_mul_inv, div_le_one hpos]
  have hαj := norm_alphaSym_le j ξ
  have hαk := norm_alphaSym_le k ξ
  have hprod : ‖alphaSym j ξ‖ * ‖alphaSym k ξ‖ ≤ (2 * Real.pi * ‖ξ‖) * (2 * Real.pi * ‖ξ‖) :=
    mul_le_mul hαj hαk (norm_nonneg _) (by positivity)
  dsimp [denomSym]
  nlinarith

private lemma memLp_of_hasTemperateGrowth_norm_le_one {g : Euclid3 → ℂ}
    (hg : g.HasTemperateGrowth) (hbound : ∀ ξ : Euclid3, ‖g ξ‖ ≤ 1) :
    MemLp g ∞ (volume : Measure Euclid3) :=
  memLp_top_of_bound hg.1.continuous.aestronglyMeasurable 1 (ae_of_all _ hbound)

private lemma resolventSym_memLp : MemLp resolventSym ∞ (volume : Measure Euclid3) :=
  memLp_of_hasTemperateGrowth_norm_le_one resolventSym_hasTemperateGrowth norm_resolventSym_le_one

private lemma firstOrderSym_memLp (j : Fin 3) :
    MemLp (firstOrderSym j) ∞ (volume : Measure Euclid3) :=
  memLp_of_hasTemperateGrowth_norm_le_one (firstOrderSym_hasTemperateGrowth j)
    (norm_firstOrderSym_le_one j)

private lemma secondOrderSym_memLp (j k : Fin 3) :
    MemLp (secondOrderSym j k) ∞ (volume : Measure Euclid3) :=
  memLp_of_hasTemperateGrowth_norm_le_one (secondOrderSym_hasTemperateGrowth j k)
    (norm_secondOrderSym_le_one j k)

private lemma lineDerivOp_eq_fourierMultiplier_alphaSym (j : Fin 3) (T : 𝓢'(Euclid3, ℂ)) :
    ∂_{EuclideanSpace.single j (1 : ℝ)} T =
      TemperedDistribution.fourierMultiplierCLM ℂ (alphaSym j) T := by
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM, alphaSym_eq_inner j,
    TemperedDistribution.fourierMultiplierCLM_smul (by fun_prop), smul_apply]

private lemma resolventSym_mul_alphaSym (j : Fin 3) :
    resolventSym * alphaSym j = firstOrderSym j := by
  ext ξ
  simp [firstOrderSym, mul_comm]

private lemma firstOrderSym_mul_alphaSym (j k : Fin 3) :
    firstOrderSym j * alphaSym k = secondOrderSym j k := by
  ext ξ
  simp only [Pi.mul_apply, firstOrderSym, secondOrderSym]
  ring

private lemma secondOrderSym_comm (j k : Fin 3) :
    secondOrderSym j k = secondOrderSym k j := by
  ext ξ
  simp only [secondOrderSym]
  ring

private lemma resolventSym_sub_secondOrderSym_sum :
    resolventSym + -(secondOrderSym 0 0) + -(secondOrderSym 1 1) + -(secondOrderSym 2 2) =
      fun _ ↦ (1 : ℂ) := by
  ext ξ
  have hnorm_sq : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs]
  have hd_ne : (denomSym ξ : ℂ) ≠ 0 := by
    exact_mod_cast (denomSym_pos ξ).ne'
  have hnum : (1 : ℂ) - alphaSym 0 ξ * alphaSym 0 ξ - alphaSym 1 ξ * alphaSym 1 ξ -
      alphaSym 2 ξ * alphaSym 2 ξ = (denomSym ξ : ℂ) := by
    simp only [alphaSym, denomSym, hnorm_sq]
    push_cast
    linear_combination
      ((2 * (Real.pi : ℂ)) ^ 2 * ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2)) *
        (by rw [Complex.I_sq]; ring : -(Complex.I ^ 2) - 1 = 0)
  simp only [Pi.add_apply, Pi.neg_apply, secondOrderSym, resolventSym, Complex.ofReal_inv]
  calc ((denomSym ξ : ℂ))⁻¹ + -(alphaSym 0 ξ * alphaSym 0 ξ * ((denomSym ξ : ℂ))⁻¹) +
        -(alphaSym 1 ξ * alphaSym 1 ξ * ((denomSym ξ : ℂ))⁻¹) +
        -(alphaSym 2 ξ * alphaSym 2 ξ * ((denomSym ξ : ℂ))⁻¹)
      = ((1 : ℂ) - alphaSym 0 ξ * alphaSym 0 ξ - alphaSym 1 ξ * alphaSym 1 ξ -
          alphaSym 2 ξ * alphaSym 2 ξ) * ((denomSym ξ : ℂ))⁻¹ := by ring
    _ = (denomSym ξ : ℂ) * ((denomSym ξ : ℂ))⁻¹ := by rw [hnum]
    _ = 1 := mul_inv_cancel₀ hd_ne

private lemma fourierMultiplier_resolvent_cancel (T : 𝓢'(Euclid3, ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ resolventSym T -
      TemperedDistribution.fourierMultiplierCLM ℂ (secondOrderSym 0 0) T -
      TemperedDistribution.fourierMultiplierCLM ℂ (secondOrderSym 1 1) T -
      TemperedDistribution.fourierMultiplierCLM ℂ (secondOrderSym 2 2) T = T := by
  have hneg (j : Fin 3) :
      -TemperedDistribution.fourierMultiplierCLM ℂ (secondOrderSym j j) T =
        TemperedDistribution.fourierMultiplierCLM ℂ (-(secondOrderSym j j)) T := by
    have h1 : -(secondOrderSym j j) = (-1 : ℂ) • secondOrderSym j j := by ext ξ; simp
    rw [h1, TemperedDistribution.fourierMultiplierCLM_smul (secondOrderSym_hasTemperateGrowth j j)]
    simp
  have htg_neg (j : Fin 3) : (-(secondOrderSym j j)).HasTemperateGrowth :=
    (secondOrderSym_hasTemperateGrowth j j).neg
  have h1 := TemperedDistribution.fourierMultiplierCLM_add (F := ℂ)
    resolventSym_hasTemperateGrowth (htg_neg 0)
  have h2 := TemperedDistribution.fourierMultiplierCLM_add (F := ℂ)
    (resolventSym_hasTemperateGrowth.add (htg_neg 0)) (htg_neg 1)
  have h3 := TemperedDistribution.fourierMultiplierCLM_add (F := ℂ)
    ((resolventSym_hasTemperateGrowth.add (htg_neg 0)).add (htg_neg 1)) (htg_neg 2)
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, hneg 0, hneg 1, hneg 2]
  have hsum :
      TemperedDistribution.fourierMultiplierCLM ℂ resolventSym T +
        TemperedDistribution.fourierMultiplierCLM ℂ (-(secondOrderSym 0 0)) T +
        TemperedDistribution.fourierMultiplierCLM ℂ (-(secondOrderSym 1 1)) T +
        TemperedDistribution.fourierMultiplierCLM ℂ (-(secondOrderSym 2 2)) T =
      TemperedDistribution.fourierMultiplierCLM ℂ
        (resolventSym + -(secondOrderSym 0 0) + -(secondOrderSym 1 1) +
          -(secondOrderSym 2 2)) T := by
    rw [h3, h2, h1]
    simp
  rw [hsum, resolventSym_sub_secondOrderSym_sum, TemperedDistribution.fourierMultiplierCLM_const]
  simp

end ShiftedLaplacianSymbols

section RealH0CurlToTemperedDistributions

private lemma memLp_indicator_coord {Ω : Set Euclid3} (hΩ : MeasurableSet Ω)
    (u : Lp Euclid3 2 (volume.restrict Ω)) (j : Fin 3) :
    MemLp (Ω.indicator fun x ↦ u x j) 2 (volume : Measure Euclid3) := by
  have hcoord : MemLp (fun x ↦ u x j) 2 (volume.restrict Ω) :=
    (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).comp_memLp u
  rw [memLp_iff, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]
  exact hcoord.eLpNorm_lt_top

private lemma norm_ofReal_indicator_coord_le {Ω : Set Euclid3} (hΩ : MeasurableSet Ω)
    (u : Lp Euclid3 2 (volume.restrict Ω)) (j : Fin 3) :
    ‖Complex.ofRealCLM.compLp ((memLp_indicator_coord hΩ u j).toLp _)‖ ≤ ‖u‖ := by
  have hre : ‖Complex.ofRealCLM.compLp ((memLp_indicator_coord hΩ u j).toLp _)‖ ≤
      ‖(memLp_indicator_coord hΩ u j).toLp _‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp
      ((memLp_indicator_coord hΩ u j).toLp _)] with x hx
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
  refine hre.trans ?_
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]
  refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top u).ne ?_
  exact eLpNorm_mono ((EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).comp_memLp u).aestronglyMeasurable
    fun x ↦ PiLp.norm_apply_le (u x) j

private lemma distributional_curl_component {Ω : Set Euclid3} (hΩ : MeasurableSet Ω)
    (u w : Lp Euclid3 2 (volume.restrict Ω)) (a b c : Fin 3)
    (hcurl : ∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, (u x a * partialDerivReal b φ x - u x b * partialDerivReal a φ x) =
        ∫ x in Ω, w x c * φ x) :
    let U : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3) :=
      fun j ↦ Complex.ofRealCLM.compLp ((memLp_indicator_coord hΩ u j).toLp _)
    let W : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3) :=
      fun j ↦ Complex.ofRealCLM.compLp ((memLp_indicator_coord hΩ w j).toLp _)
    ∂_{EuclideanSpace.single a (1 : ℝ)}
        ((U b : Lp ℂ 2 (volume : Measure Euclid3)) : 𝓢'(Euclid3, ℂ)) -
      ∂_{EuclideanSpace.single b (1 : ℝ)}
        ((U a : Lp ℂ 2 (volume : Measure Euclid3)) : 𝓢'(Euclid3, ℂ)) =
      ((W c : Lp ℂ 2 (volume : Measure Euclid3)) : 𝓢'(Euclid3, ℂ)) := by
  intro U W
  apply TemperedDistribution.ext_real
  intro φ hφc
  have hφ_cd : ContDiff ℝ ∞ (φ : Euclid3 → ℝ) := φ.smooth ⊤
  have hline (i : Fin 3) (x : Euclid3) :
      lineDeriv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) = partialDerivReal i φ x :=
    (hφ_cd.differentiable (by simp) x).lineDeriv_eq_fderiv
  have hpost (i : Fin 3) :
      ∂_{EuclideanSpace.single i (1 : ℝ)} (φ.postcompCLM Complex.ofRealCLM) =
        (∂_{EuclideanSpace.single i (1 : ℝ)} φ).postcompCLM Complex.ofRealCLM := by
    simp only [lineDerivOp_postcompCLM]
  have hu_pair (i j : Fin 3) :
      ((U j : Lp ℂ 2 (volume : Measure Euclid3)) : 𝓢'(Euclid3, ℂ))
          (∂_{EuclideanSpace.single i (1 : ℝ)} (φ.postcompCLM Complex.ofRealCLM)) =
        ((∫ x in Ω, u x j * partialDerivReal i φ x : ℝ) : ℂ) := by
    rw [hpost i, Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
    congr 1
    have hae : (fun x ↦ (∂_{EuclideanSpace.single i (1 : ℝ)} φ) x *
        ((memLp_indicator_coord hΩ u j).toLp _ : Euclid3 → ℝ) x) =ᵐ[volume]
        Ω.indicator (fun x ↦ u x j * partialDerivReal i φ x) := by
      filter_upwards [(memLp_indicator_coord hΩ u j).coeFn_toLp] with x hx
      rw [hx, SchwartzMap.lineDerivOp_apply, hline i x]
      by_cases hxΩ : x ∈ Ω
      · simp [Set.indicator_of_mem hxΩ, mul_comm]
      · simp [Set.indicator_of_notMem hxΩ]
    rw [integral_congr_ae hae, integral_indicator hΩ]
  have hw_pair :
      ((W c : Lp ℂ 2 (volume : Measure Euclid3)) : 𝓢'(Euclid3, ℂ))
          (φ.postcompCLM Complex.ofRealCLM) =
        ((∫ x in Ω, w x c * φ x : ℝ) : ℂ) := by
    rw [Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
    congr 1
    have hae : (fun x ↦ (φ : Euclid3 → ℝ) x *
        ((memLp_indicator_coord hΩ w c).toLp _ : Euclid3 → ℝ) x) =ᵐ[volume]
        Ω.indicator (fun x ↦ w x c * φ x) := by
      filter_upwards [(memLp_indicator_coord hΩ w c).coeFn_toLp] with x hx
      rw [hx]
      by_cases hxΩ : x ∈ Ω
      · simp [Set.indicator_of_mem hxΩ, mul_comm]
      · simp [Set.indicator_of_notMem hxΩ]
    rw [integral_congr_ae hae, integral_indicator hΩ]
  have hint_prod (i j : Fin 3) :
      Integrable (fun x ↦ u x j * partialDerivReal i φ x) (volume.restrict Ω) := by
    have hu_j : MemLp (fun x ↦ u x j) 2 (volume.restrict Ω) :=
      (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).comp_memLp u
    have hpd : MemLp (partialDerivReal i φ) 2 (volume.restrict Ω) :=
      (((contDiff_partialDerivReal i hφ_cd).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_partialDerivReal i hφc))).restrict Ω
    exact hu_j.integrable_mul hpd
  simp only [sub_apply, TemperedDistribution.lineDerivOp_apply_apply,
    map_neg, hu_pair, hw_pair, neg_sub_neg]
  rw [← Complex.ofReal_sub, ← integral_sub (hint_prod b a) (hint_prod a b), hcurl φ hφ_cd hφc]

end RealH0CurlToTemperedDistributions

section ShiftedHelmholtzAssembly

private lemma w1p_of_complex_lineDeriv
    (fC : Lp ℂ 2 (volume : Measure Euclid3))
    (dfC : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3))
    (hderiv : ∀ k : Fin 3,
      ∂_{EuclideanSpace.single k (1 : ℝ)} (fC : 𝓢'(Euclid3, ℂ)) = (dfC k : 𝓢'(Euclid3, ℂ))) :
    ∃ v : W1p (volume : Measure Euclid3) ⊤ 2,
      (∀ᵐ x ∂(volume : Measure Euclid3), W1p.value v x = (fC x).re) ∧
      (∀ k : Fin 3, ∀ᵐ x ∂(volume : Measure Euclid3), W1p.gradient v x k = (dfC k x).re) ∧
      ‖v‖ ≤ ‖fC‖ + ∑ k : Fin 3, ‖dfC k‖ := by
  have hμ : (volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3) = volume := by
    simp
  let fRe : Lp ℝ 2 (volume : Measure Euclid3) := Complex.reCLM.compLp fC
  let dfRe : Fin 3 → Lp ℝ 2 (volume : Measure Euclid3) := fun k ↦ Complex.reCLM.compLp (dfC k)
  let eCLM : Fin 3 → (ℝ →L[ℝ] Euclid3) := fun k ↦
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single k (1 : ℝ))
  let gTerm : Fin 3 → Lp Euclid3 2 (volume : Measure Euclid3) :=
    fun k ↦ (eCLM k).compLp (dfRe k)
  let gVol : Lp Euclid3 2 (volume : Measure Euclid3) := gTerm 0 + gTerm 1 + gTerm 2
  have hf_norm : ‖fRe‖ ≤ ‖fC‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Complex.reCLM.coeFn_compLp fC] with x hx
    rw [hx, Complex.reCLM_apply, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm (fC x)
  have hdf_norm (k : Fin 3) : ‖dfRe k‖ ≤ ‖dfC k‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Complex.reCLM.coeFn_compLp (dfC k)] with x hx
    rw [hx, Complex.reCLM_apply, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm (dfC k x)
  have hgTerm_norm (k : Fin 3) : ‖gTerm k‖ ≤ ‖dfC k‖ := by
    have hterm : ‖gTerm k‖ ≤ ‖dfRe k‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(eCLM k).coeFn_compLp (dfRe k)] with x hx
      rw [hx]
      have hsingle : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 k
      simp [eCLM, norm_smul, hsingle]
    exact hterm.trans (hdf_norm k)
  have hg_norm : ‖gVol‖ ≤ ∑ k : Fin 3, ‖dfC k‖ := by
    rw [Fin.sum_univ_three]
    calc ‖gVol‖ ≤ ‖gTerm 0 + gTerm 1‖ + ‖gTerm 2‖ := norm_add_le _ _
      _ ≤ ‖gTerm 0‖ + ‖gTerm 1‖ + ‖gTerm 2‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖dfC 0‖ + ‖dfC 1‖ + ‖dfC 2‖ := by
        linarith [hgTerm_norm 0, hgTerm_norm 1, hgTerm_norm 2]
  have hg_ae : ∀ᵐ x ∂(volume : Measure Euclid3), ∀ k : Fin 3, gVol x k = (dfC k x).re := by
    have hterm_ae (k : Fin 3) : ∀ᵐ x ∂(volume : Measure Euclid3),
        (gTerm k : Euclid3 → Euclid3) x = (dfC k x).re • EuclideanSpace.single k (1 : ℝ) := by
      filter_upwards [(eCLM k).coeFn_compLp (dfRe k), Complex.reCLM.coeFn_compLp (dfC k)] with
        x h1 h2
      rw [h1]
      dsimp only [eCLM, dfRe]
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, h2,
        Complex.reCLM_apply]
    filter_upwards [Lp.coeFn_add (gTerm 0 + gTerm 1) (gTerm 2), Lp.coeFn_add (gTerm 0) (gTerm 1),
      hterm_ae 0, hterm_ae 1, hterm_ae 2] with x hadd1 hadd0 h0 h1 h2 k
    have hx : gVol x = (dfC 0 x).re • EuclideanSpace.single 0 (1 : ℝ) +
        (dfC 1 x).re • EuclideanSpace.single 1 (1 : ℝ) +
        (dfC 2 x).re • EuclideanSpace.single 2 (1 : ℝ) := by
      change (gTerm 0 + gTerm 1 + gTerm 2) x = _
      rw [hadd1, Pi.add_apply, hadd0, Pi.add_apply, h0, h1, h2]
    rw [hx]
    fin_cases k <;> simp [EuclideanSpace.single]
  have hf_top : MemLp (fRe : Euclid3 → ℝ) 2
      ((volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
    rw [hμ]
    exact Lp.memLp fRe
  have hg_top : MemLp (gVol : Euclid3 → Euclid3) 2
      ((volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
    rw [hμ]
    exact Lp.memLp gVol
  let uTop : Lp ℝ 2 ((volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3)) :=
    hf_top.toLp fRe
  let gTop : Lp Euclid3 2
      ((volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3)) :=
    hg_top.toLp gVol
  have huTop_ae : ∀ᵐ x ∂(volume : Measure Euclid3), uTop x = (fC x).re := by
    have h1 : uTop =ᵐ[volume] fRe := by simpa [hμ] using hf_top.coeFn_toLp
    filter_upwards [h1, Complex.reCLM.coeFn_compLp fC] with x hx1 hx2
    rw [hx1, hx2, Complex.reCLM_apply]
  have hgTop_ae : ∀ᵐ x ∂(volume : Measure Euclid3), ∀ k : Fin 3, gTop x k = (dfC k x).re := by
    have h1 : gTop =ᵐ[volume] gVol := by simpa [hμ] using hg_top.coeFn_toLp
    filter_upwards [h1, hg_ae] with x hx1 hx2 k
    rw [hx1, hx2 k]
  have huTop_loc : LocallyIntegrableOn uTop ((⊤ : Opens Euclid3) : Set Euclid3) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp uTop).locallyIntegrable one_le_two)
  have hweak : HasWeakFDerivOn (volume : Measure Euclid3) ⊤ uTop
      (fun x ↦ innerSL ℝ (gTop x)) := by
    refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.hasWeakFDerivOn_of_forall
      huTop_loc fun k ↦ ?_
    have hbase : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis k =
        EuclideanSpace.single k (1 : ℝ) := by
      simp
    rw [hbase]
    have hlineC : HasWeakLineDerivOn (volume : Measure Euclid3) ⊤ (fC : Euclid3 → ℂ)
        (dfC k : Euclid3 → ℂ) (EuclideanSpace.single k (1 : ℝ)) :=
      TauCeti.hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq (hderiv k)
    have hlineR := hlineC.clm_comp Complex.reCLM
    refine (hlineR.congr_ae ?_).congr_ae_deriv ?_
    · exact (huTop_ae.mono fun x hx ↦ hx.symm).filter_mono (ae_mono Measure.restrict_le_self)
    · refine (hgTop_ae.mono fun x hx ↦ ?_).filter_mono (ae_mono Measure.restrict_le_self)
      simp [EuclideanSpace.inner_single_right, hx k]
  let v : W1p (volume : Measure Euclid3) ⊤ 2 := W1p.mk uTop gTop hweak
  refine ⟨v, ?_, ?_, ?_⟩
  · simpa [v] using huTop_ae
  · intro k
    filter_upwards [hgTop_ae] with x hx
    simpa [v] using hx k
  · have hu_norm : ‖uTop‖ = ‖fRe‖ := by
      rw [Lp.norm_toLp, hμ, Lp.norm_def]
    have hgv_norm : ‖gTop‖ = ‖gVol‖ := by
      rw [Lp.norm_toLp, hμ, Lp.norm_def]
    calc ‖v‖ ≤ ‖W1p.value v‖ + ‖W1p.gradient v‖ := W1p.norm_le_norm_value_add_norm_gradient v
      _ = ‖uTop‖ + ‖gTop‖ := by simp [v]
      _ = ‖fRe‖ + ‖gVol‖ := by rw [hu_norm, hgv_norm]
      _ ≤ ‖fC‖ + ∑ k : Fin 3, ‖dfC k‖ := add_le_add hf_norm hg_norm

private lemma helmholtz_component_eq {U : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3)}
    {W : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3)}
    {j a b : Fin 3} (hperm : ({j, a, b} : Finset (Fin 3)) = Finset.univ)
    (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b)
    (hWb : ∂_{EuclideanSpace.single j (1 : ℝ)} (U a : 𝓢'(Euclid3, ℂ)) -
      ∂_{EuclideanSpace.single a (1 : ℝ)} (U j : 𝓢'(Euclid3, ℂ)) = (W b : 𝓢'(Euclid3, ℂ)))
    (hWa : ∂_{EuclideanSpace.single b (1 : ℝ)} (U j : 𝓢'(Euclid3, ℂ)) -
      ∂_{EuclideanSpace.single j (1 : ℝ)} (U b : 𝓢'(Euclid3, ℂ)) = (W a : 𝓢'(Euclid3, ℂ))) :
    l2FourierMul (firstOrderSym a) (firstOrderSym_memLp a) (W b) -
      l2FourierMul (firstOrderSym b) (firstOrderSym_memLp b) (W a) +
      l2FourierMul resolventSym resolventSym_memLp (U j) +
      -(l2FourierMul (secondOrderSym 0 j) (secondOrderSym_memLp 0 j) (U 0) +
        l2FourierMul (secondOrderSym 1 j) (secondOrderSym_memLp 1 j) (U 1) +
        l2FourierMul (secondOrderSym 2 j) (secondOrderSym_memLp 2 j) (U 2)) = U j := by
  have hinj : Function.Injective
      (Lp.toTemperedDistributionCLM (E := Euclid3) ℂ (volume : Measure Euclid3) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  apply hinj
  simp only [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_add,
    Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_neg,
    toTemperedDistribution_l2FourierMul (firstOrderSym_hasTemperateGrowth _),
    toTemperedDistribution_l2FourierMul resolventSym_hasTemperateGrowth,
    toTemperedDistribution_l2FourierMul (secondOrderSym_hasTemperateGrowth _ _)]
  let M := TemperedDistribution.fourierMultiplierCLM (E := Euclid3) ℂ
  have hM_Wb :
      M (firstOrderSym a) (W b : 𝓢'(Euclid3, ℂ)) =
        M (secondOrderSym a j) (U a : 𝓢'(Euclid3, ℂ)) -
        M (secondOrderSym a a) (U j : 𝓢'(Euclid3, ℂ)) := by
    rw [← hWb, map_sub, lineDerivOp_eq_fourierMultiplier_alphaSym j,
      lineDerivOp_eq_fourierMultiplier_alphaSym a,
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (alphaSym_hasTemperateGrowth j) (firstOrderSym_hasTemperateGrowth a),
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (alphaSym_hasTemperateGrowth a) (firstOrderSym_hasTemperateGrowth a),
      mul_comm (alphaSym j), firstOrderSym_mul_alphaSym a j,
      mul_comm (alphaSym a), firstOrderSym_mul_alphaSym a a]
  have hM_Wa :
      M (firstOrderSym b) (W a : 𝓢'(Euclid3, ℂ)) =
        M (secondOrderSym b b) (U j : 𝓢'(Euclid3, ℂ)) -
        M (secondOrderSym b j) (U b : 𝓢'(Euclid3, ℂ)) := by
    rw [← hWa, map_sub, lineDerivOp_eq_fourierMultiplier_alphaSym b,
      lineDerivOp_eq_fourierMultiplier_alphaSym j,
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (alphaSym_hasTemperateGrowth b) (firstOrderSym_hasTemperateGrowth b),
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (alphaSym_hasTemperateGrowth j) (firstOrderSym_hasTemperateGrowth b),
      mul_comm (alphaSym b), firstOrderSym_mul_alphaSym b b,
      mul_comm (alphaSym j), firstOrderSym_mul_alphaSym b j]
  have hsum_perm (f : Fin 3 → 𝓢'(Euclid3, ℂ)) :
      f 0 + f 1 + f 2 = f j + f a + f b := by
    have h1 : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
      rw [Fin.sum_univ_three]
    have h2 : ∑ i : Fin 3, f i = f j + f a + f b := by
      rw [← hperm, Finset.sum_insert (by simp [hja, hjb]),
        Finset.sum_insert (by simp [hab]), Finset.sum_singleton, add_assoc]
    rw [← h1, h2]
  have hdp_perm := hsum_perm fun i ↦ M (secondOrderSym i j) (U i : 𝓢'(Euclid3, ℂ))
  have hdiag_perm := hsum_perm fun i ↦ M (secondOrderSym i i) (U j : 𝓢'(Euclid3, ℂ))
  change M (firstOrderSym a) (W b : 𝓢'(Euclid3, ℂ)) -
      M (firstOrderSym b) (W a : 𝓢'(Euclid3, ℂ)) +
      M resolventSym (U j : 𝓢'(Euclid3, ℂ)) +
      -(M (secondOrderSym 0 j) (U 0 : 𝓢'(Euclid3, ℂ)) +
        M (secondOrderSym 1 j) (U 1 : 𝓢'(Euclid3, ℂ)) +
        M (secondOrderSym 2 j) (U 2 : 𝓢'(Euclid3, ℂ))) = (U j : 𝓢'(Euclid3, ℂ))
  rw [hM_Wb, hM_Wa, hdp_perm]
  have hcollect :
      M (secondOrderSym a j) (U a : 𝓢'(Euclid3, ℂ)) -
        M (secondOrderSym a a) (U j : 𝓢'(Euclid3, ℂ)) -
        (M (secondOrderSym b b) (U j : 𝓢'(Euclid3, ℂ)) -
          M (secondOrderSym b j) (U b : 𝓢'(Euclid3, ℂ))) +
        M resolventSym (U j : 𝓢'(Euclid3, ℂ)) +
        -(M (secondOrderSym j j) (U j : 𝓢'(Euclid3, ℂ)) +
          M (secondOrderSym a j) (U a : 𝓢'(Euclid3, ℂ)) +
          M (secondOrderSym b j) (U b : 𝓢'(Euclid3, ℂ))) =
      M resolventSym (U j : 𝓢'(Euclid3, ℂ)) -
        (M (secondOrderSym j j) (U j : 𝓢'(Euclid3, ℂ)) +
          M (secondOrderSym a a) (U j : 𝓢'(Euclid3, ℂ)) +
          M (secondOrderSym b b) (U j : 𝓢'(Euclid3, ℂ))) := by
    abel
  rw [hcollect, ← hdiag_perm]
  have hsub :
      M resolventSym (U j : 𝓢'(Euclid3, ℂ)) -
        (M (secondOrderSym 0 0) (U j : 𝓢'(Euclid3, ℂ)) +
          M (secondOrderSym 1 1) (U j : 𝓢'(Euclid3, ℂ)) +
          M (secondOrderSym 2 2) (U j : 𝓢'(Euclid3, ℂ))) =
      M resolventSym (U j : 𝓢'(Euclid3, ℂ)) -
        M (secondOrderSym 0 0) (U j : 𝓢'(Euclid3, ℂ)) -
        M (secondOrderSym 1 1) (U j : 𝓢'(Euclid3, ℂ)) -
        M (secondOrderSym 2 2) (U j : 𝓢'(Euclid3, ℂ)) := by
    abel
  rw [hsub]
  exact fourierMultiplier_resolvent_cancel (U j : 𝓢'(Euclid3, ℂ))

/-- **Global shifted-Laplacian Helmholtz decomposition for real $\mathbf{H}_0(\mathrm{curl},
\Omega)$ fields.** Given measurable $\Omega \subseteq \mathbb{R}^3$ and real $u, w \in
L^2(\Omega; \mathbb{R}^3)$ whose zero extensions satisfy $\nabla \times (\mathbf{1}_\Omega u) =
\mathbf{1}_\Omega w$ distributionally on $\mathbb{R}^3$, there exist $p \in W^{1,2}(\mathbb{R}^3)$
and $z_0, z_1, z_2 \in W^{1,2}(\mathbb{R}^3)$ such that $\|p\|_{W^{1,2}} \le 12 \|u\|_{L^2}$,
$\|z_j\|_{W^{1,2}} \le 8 (\|u\|_{L^2} + \|w\|_{L^2})$, and $\mathbf{1}_\Omega u = z + \nabla p$
almost everywhere on $\mathbb{R}^3$. -/
theorem exists_shiftedHelmholtz_of_realH0Curl {Ω : Set Euclid3} (hΩ : MeasurableSet Ω)
    (u w : Lp Euclid3 2 (volume.restrict Ω))
    (h0 : ∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, (u x 1 * partialDerivReal 2 φ x - u x 2 * partialDerivReal 1 φ x) =
        ∫ x in Ω, w x 0 * φ x)
    (h1 : ∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, (u x 2 * partialDerivReal 0 φ x - u x 0 * partialDerivReal 2 φ x) =
        ∫ x in Ω, w x 1 * φ x)
    (h2 : ∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, (u x 0 * partialDerivReal 1 φ x - u x 1 * partialDerivReal 0 φ x) =
        ∫ x in Ω, w x 2 * φ x) :
    ∃ (p : W1p (volume : Measure Euclid3) ⊤ 2)
      (z : Fin 3 → W1p (volume : Measure Euclid3) ⊤ 2),
      ‖p‖ ≤ 12 * ‖u‖ ∧
      (∀ j : Fin 3, ‖z j‖ ≤ 8 * (‖u‖ + ‖w‖)) ∧
      ∀ᵐ x ∂(volume : Measure Euclid3), ∀ j : Fin 3,
        Ω.indicator (u : Euclid3 → Euclid3) x j = W1p.value (z j) x + W1p.gradient p x j := by
  let U : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3) :=
    fun j ↦ Complex.ofRealCLM.compLp ((memLp_indicator_coord hΩ u j).toLp _)
  let W : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3) :=
    fun j ↦ Complex.ofRealCLM.compLp ((memLp_indicator_coord hΩ w j).toLp _)
  have hU_norm (j : Fin 3) : ‖U j‖ ≤ ‖u‖ := norm_ofReal_indicator_coord_le hΩ u j
  have hW_norm (j : Fin 3) : ‖W j‖ ≤ ‖w‖ := norm_ofReal_indicator_coord_le hΩ w j
  have hcurl0 := distributional_curl_component hΩ u w 1 2 0 h0
  have hcurl1 := distributional_curl_component hΩ u w 2 0 1 h1
  have hcurl2 := distributional_curl_component hΩ u w 0 1 2 h2
  -- Scalar potential `pC` and its distributional partial derivatives `dpC k`.
  let pC : Lp ℂ 2 (volume : Measure Euclid3) :=
    -(l2FourierMul (firstOrderSym 0) (firstOrderSym_memLp 0) (U 0) +
      l2FourierMul (firstOrderSym 1) (firstOrderSym_memLp 1) (U 1) +
      l2FourierMul (firstOrderSym 2) (firstOrderSym_memLp 2) (U 2))
  let dpC : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3) := fun k ↦
    -(l2FourierMul (secondOrderSym 0 k) (secondOrderSym_memLp 0 k) (U 0) +
      l2FourierMul (secondOrderSym 1 k) (secondOrderSym_memLp 1 k) (U 1) +
      l2FourierMul (secondOrderSym 2 k) (secondOrderSym_memLp 2 k) (U 2))
  have hp_deriv (k : Fin 3) :
      ∂_{EuclideanSpace.single k (1 : ℝ)} (pC : 𝓢'(Euclid3, ℂ)) = (dpC k : 𝓢'(Euclid3, ℂ)) := by
    simp only [pC, dpC, Lp.toTemperedDistribution_neg, Lp.toTemperedDistribution_add, map_neg,
      map_add, toTemperedDistribution_l2FourierMul (firstOrderSym_hasTemperateGrowth _),
      toTemperedDistribution_l2FourierMul (secondOrderSym_hasTemperateGrowth _ _),
      lineDerivOp_eq_fourierMultiplier_alphaSym k,
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (firstOrderSym_hasTemperateGrowth _) (alphaSym_hasTemperateGrowth k),
      firstOrderSym_mul_alphaSym]
  obtain ⟨p, hp_val, hp_grad, hp_norm_sum⟩ := w1p_of_complex_lineDeriv pC dpC hp_deriv
  have hpC_norm : ‖pC‖ ≤ 3 * ‖u‖ := by
    have hm (j : Fin 3) :
        ‖l2FourierMul (firstOrderSym j) (firstOrderSym_memLp j) (U j)‖ ≤ ‖u‖ :=
      ((norm_l2FourierMul_le _ zero_le_one (norm_firstOrderSym_le_one j) (U j)).trans
        (by rw [one_mul])).trans (hU_norm j)
    calc ‖pC‖ = ‖l2FourierMul (firstOrderSym 0) (firstOrderSym_memLp 0) (U 0) +
          l2FourierMul (firstOrderSym 1) (firstOrderSym_memLp 1) (U 1) +
          l2FourierMul (firstOrderSym 2) (firstOrderSym_memLp 2) (U 2)‖ := norm_neg _
      _ ≤ ‖l2FourierMul (firstOrderSym 0) (firstOrderSym_memLp 0) (U 0) +
            l2FourierMul (firstOrderSym 1) (firstOrderSym_memLp 1) (U 1)‖ +
          ‖l2FourierMul (firstOrderSym 2) (firstOrderSym_memLp 2) (U 2)‖ := norm_add_le _ _
      _ ≤ ‖l2FourierMul (firstOrderSym 0) (firstOrderSym_memLp 0) (U 0)‖ +
          ‖l2FourierMul (firstOrderSym 1) (firstOrderSym_memLp 1) (U 1)‖ +
          ‖l2FourierMul (firstOrderSym 2) (firstOrderSym_memLp 2) (U 2)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 3 * ‖u‖ := by linarith [hm 0, hm 1, hm 2]
  have hdpC_norm (k : Fin 3) : ‖dpC k‖ ≤ 3 * ‖u‖ := by
    have hm (j : Fin 3) :
        ‖l2FourierMul (secondOrderSym j k) (secondOrderSym_memLp j k) (U j)‖ ≤ ‖u‖ :=
      ((norm_l2FourierMul_le _ zero_le_one (norm_secondOrderSym_le_one j k) (U j)).trans
        (by rw [one_mul])).trans (hU_norm j)
    calc ‖dpC k‖ = ‖l2FourierMul (secondOrderSym 0 k) (secondOrderSym_memLp 0 k) (U 0) +
          l2FourierMul (secondOrderSym 1 k) (secondOrderSym_memLp 1 k) (U 1) +
          l2FourierMul (secondOrderSym 2 k) (secondOrderSym_memLp 2 k) (U 2)‖ := norm_neg _
      _ ≤ ‖l2FourierMul (secondOrderSym 0 k) (secondOrderSym_memLp 0 k) (U 0) +
            l2FourierMul (secondOrderSym 1 k) (secondOrderSym_memLp 1 k) (U 1)‖ +
          ‖l2FourierMul (secondOrderSym 2 k) (secondOrderSym_memLp 2 k) (U 2)‖ := norm_add_le _ _
      _ ≤ ‖l2FourierMul (secondOrderSym 0 k) (secondOrderSym_memLp 0 k) (U 0)‖ +
          ‖l2FourierMul (secondOrderSym 1 k) (secondOrderSym_memLp 1 k) (U 1)‖ +
          ‖l2FourierMul (secondOrderSym 2 k) (secondOrderSym_memLp 2 k) (U 2)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 3 * ‖u‖ := by linarith [hm 0, hm 1, hm 2]
  have hp_norm : ‖p‖ ≤ 12 * ‖u‖ := by
    rw [Fin.sum_univ_three] at hp_norm_sum
    linarith [hpC_norm, hdpC_norm 0, hdpC_norm 1, hdpC_norm 2]
  -- Regular vector part `zC j` and its distributional partial derivatives `dzC j k`.
  let cycA : Fin 3 → Fin 3 := ![1, 2, 0]
  let cycB : Fin 3 → Fin 3 := ![2, 0, 1]
  let zC : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3) := fun j ↦
    l2FourierMul (firstOrderSym (cycA j)) (firstOrderSym_memLp (cycA j)) (W (cycB j)) -
      l2FourierMul (firstOrderSym (cycB j)) (firstOrderSym_memLp (cycB j)) (W (cycA j)) +
      l2FourierMul resolventSym resolventSym_memLp (U j)
  let dzC : Fin 3 → Fin 3 → Lp ℂ 2 (volume : Measure Euclid3) := fun j k ↦
    l2FourierMul (secondOrderSym (cycA j) k) (secondOrderSym_memLp (cycA j) k) (W (cycB j)) -
      l2FourierMul (secondOrderSym (cycB j) k) (secondOrderSym_memLp (cycB j) k) (W (cycA j)) +
      l2FourierMul (firstOrderSym k) (firstOrderSym_memLp k) (U j)
  have hz_deriv (j k : Fin 3) :
      ∂_{EuclideanSpace.single k (1 : ℝ)} (zC j : 𝓢'(Euclid3, ℂ)) =
        (dzC j k : 𝓢'(Euclid3, ℂ)) := by
    simp only [zC, dzC, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sub, map_add,
      map_sub, toTemperedDistribution_l2FourierMul (firstOrderSym_hasTemperateGrowth _),
      toTemperedDistribution_l2FourierMul (secondOrderSym_hasTemperateGrowth _ _),
      toTemperedDistribution_l2FourierMul resolventSym_hasTemperateGrowth,
      lineDerivOp_eq_fourierMultiplier_alphaSym k,
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (firstOrderSym_hasTemperateGrowth _) (alphaSym_hasTemperateGrowth k),
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        resolventSym_hasTemperateGrowth (alphaSym_hasTemperateGrowth k),
      firstOrderSym_mul_alphaSym, resolventSym_mul_alphaSym]
  have hz_exists (j : Fin 3) :
      ∃ zj : W1p (volume : Measure Euclid3) ⊤ 2,
        (∀ᵐ x ∂(volume : Measure Euclid3), W1p.value zj x = (zC j x).re) ∧
        ‖zj‖ ≤ 8 * (‖u‖ + ‖w‖) := by
    obtain ⟨zj, hzj_val, _, hzj_norm_sum⟩ := w1p_of_complex_lineDeriv (zC j) (dzC j) (hz_deriv j)
    have hzC_norm : ‖zC j‖ ≤ ‖u‖ + 2 * ‖w‖ := by
      have h1 : ‖l2FourierMul (firstOrderSym (cycA j)) (firstOrderSym_memLp (cycA j))
          (W (cycB j))‖ ≤ ‖w‖ :=
        ((norm_l2FourierMul_le _ zero_le_one (norm_firstOrderSym_le_one _) _).trans
          (by rw [one_mul])).trans (hW_norm _)
      have h2 : ‖l2FourierMul (firstOrderSym (cycB j)) (firstOrderSym_memLp (cycB j))
          (W (cycA j))‖ ≤ ‖w‖ :=
        ((norm_l2FourierMul_le _ zero_le_one (norm_firstOrderSym_le_one _) _).trans
          (by rw [one_mul])).trans (hW_norm _)
      have h3 : ‖l2FourierMul resolventSym resolventSym_memLp (U j)‖ ≤ ‖u‖ :=
        ((norm_l2FourierMul_le _ zero_le_one norm_resolventSym_le_one _).trans
          (by rw [one_mul])).trans (hU_norm j)
      calc ‖zC j‖
          ≤ ‖l2FourierMul (firstOrderSym (cycA j)) (firstOrderSym_memLp (cycA j)) (W (cycB j)) -
              l2FourierMul (firstOrderSym (cycB j)) (firstOrderSym_memLp (cycB j)) (W (cycA j))‖ +
            ‖l2FourierMul resolventSym resolventSym_memLp (U j)‖ := norm_add_le _ _
        _ ≤ ‖l2FourierMul (firstOrderSym (cycA j)) (firstOrderSym_memLp (cycA j)) (W (cycB j))‖ +
            ‖l2FourierMul (firstOrderSym (cycB j)) (firstOrderSym_memLp (cycB j)) (W (cycA j))‖ +
            ‖l2FourierMul resolventSym resolventSym_memLp (U j)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ‖u‖ + 2 * ‖w‖ := by linarith
    have hdzC_norm (k : Fin 3) : ‖dzC j k‖ ≤ ‖u‖ + 2 * ‖w‖ := by
      have h1 : ‖l2FourierMul (secondOrderSym (cycA j) k) (secondOrderSym_memLp (cycA j) k)
          (W (cycB j))‖ ≤ ‖w‖ :=
        ((norm_l2FourierMul_le _ zero_le_one (norm_secondOrderSym_le_one _ _) _).trans
          (by rw [one_mul])).trans (hW_norm _)
      have h2 : ‖l2FourierMul (secondOrderSym (cycB j) k) (secondOrderSym_memLp (cycB j) k)
          (W (cycA j))‖ ≤ ‖w‖ :=
        ((norm_l2FourierMul_le _ zero_le_one (norm_secondOrderSym_le_one _ _) _).trans
          (by rw [one_mul])).trans (hW_norm _)
      have h3 : ‖l2FourierMul (firstOrderSym k) (firstOrderSym_memLp k) (U j)‖ ≤ ‖u‖ :=
        ((norm_l2FourierMul_le _ zero_le_one (norm_firstOrderSym_le_one k) _).trans
          (by rw [one_mul])).trans (hU_norm j)
      calc ‖dzC j k‖
          ≤ ‖l2FourierMul (secondOrderSym (cycA j) k) (secondOrderSym_memLp (cycA j) k)
                (W (cycB j)) -
              l2FourierMul (secondOrderSym (cycB j) k) (secondOrderSym_memLp (cycB j) k)
                (W (cycA j))‖ +
            ‖l2FourierMul (firstOrderSym k) (firstOrderSym_memLp k) (U j)‖ := norm_add_le _ _
        _ ≤ ‖l2FourierMul (secondOrderSym (cycA j) k) (secondOrderSym_memLp (cycA j) k)
                (W (cycB j))‖ +
            ‖l2FourierMul (secondOrderSym (cycB j) k) (secondOrderSym_memLp (cycB j) k)
                (W (cycA j))‖ +
            ‖l2FourierMul (firstOrderSym k) (firstOrderSym_memLp k) (U j)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ‖u‖ + 2 * ‖w‖ := by linarith
    refine ⟨zj, hzj_val, ?_⟩
    rw [Fin.sum_univ_three] at hzj_norm_sum
    linarith [hzC_norm, hdzC_norm 0, hdzC_norm 1, hdzC_norm 2, norm_nonneg u]
  choose z hz_val hz_norm using hz_exists
  have hsplit_lp (j : Fin 3) : zC j + dpC j = U j := by
    fin_cases j
    · exact helmholtz_component_eq (j := 0) (a := 1) (b := 2) (by decide) (by decide)
        (by decide) (by decide) hcurl2 hcurl1
    · exact helmholtz_component_eq (j := 1) (a := 2) (b := 0) (by decide) (by decide)
        (by decide) (by decide) hcurl0 hcurl2
    · exact helmholtz_component_eq (j := 2) (a := 0) (b := 1) (by decide) (by decide)
        (by decide) (by decide) hcurl1 hcurl0
  refine ⟨p, z, hp_norm, hz_norm, ?_⟩
  rw [ae_all_iff]
  intro j
  have hadd_ae : (fun x ↦ zC j x + dpC j x) =ᵐ[volume] U j := by
    have h1 := Lp.coeFn_add (zC j) (dpC j)
    rw [hsplit_lp j] at h1
    exact h1.symm
  filter_upwards [hz_val j, hp_grad j, hadd_ae,
    Complex.ofRealCLM.coeFn_compLp ((memLp_indicator_coord hΩ u j).toLp _),
    (memLp_indicator_coord hΩ u j).coeFn_toLp] with x hzv hpg hadd hU1 hU2
  have hre : (zC j x).re + (dpC j x).re = (U j x).re := by
    rw [← Complex.add_re, hadd]
  rw [hzv, hpg, hre, hU1, Complex.ofRealCLM_apply, Complex.ofReal_re, hU2]
  by_cases hxΩ : x ∈ Ω
  · simp [Set.indicator_of_mem hxΩ]
  · simp [Set.indicator_of_notMem hxΩ]

end ShiftedHelmholtzAssembly

end MeasureTheory
