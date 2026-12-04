module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Logarithmic Laplacian: Constants, Weighted Tail Space, and Pointwise Operator

This module defines the pointwise logarithmic Laplacian on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`):
the normalization constant `C_n = π^(-n/2) Γ(n/2)` (`logLaplacianConst`), the zero-order spectral
shift `ρ_n = 2 log 2 + ψ(n/2) - γ` (`logLaplacianShift`), the logarithmic tail space `L_0(ℝⁿ)`
(`InLogTailSpace`), the local `C^{1,1}` regularity predicate (`IsC11LocOn`), the truncated singular
integral (`logLaplacianPVTrunc`), the Cauchy principal value operator `(-Δ)^L` (`logLaplacianPV`),
and the full logarithmic Laplacian `L_Δ = (-Δ)^L + ρ_n` (`logLaplacian`).

It proves strict positivity of `C_n`, strict monotonicity and exact sign characterization of `ρ_n`
(`ρ_1 = -2 γ < 0` and `ρ_n > 0` for all `n ≥ 2`), existence of the principal-value limit and the
symmetric second-difference decomposition on `L_0 ∩ C^{1,1}_{loc}(U)`, linearity, and equivariance
under Euclidean affine isometries.

## Main declarations

- `PaperLib.PDE.logLaplacianConst`, `PaperLib.PDE.logLaplacianConst_pos`: normalization constant
  $C_n = \pi^{-n/2} \Gamma(n/2) > 0$.
- `PaperLib.PDE.logLaplacianShift`, `PaperLib.PDE.logLaplacianShift_one`,
  `PaperLib.PDE.logLaplacianShift_one_neg`, `PaperLib.PDE.logLaplacianShift_two`,
  `PaperLib.PDE.logLaplacianShift_pos`, `PaperLib.PDE.strictMonoOn_logLaplacianShift`:
  spectral shift $\rho_n = 2 \log 2 + \psi(n/2) - \gamma$ with $\rho_1 = -2\gamma < 0$ and
  $\rho_n > 0$ for $n \ge 2$.
- `PaperLib.PDE.InLogTailSpace`, `PaperLib.PDE.IsC11LocOn`: the weighted tail space
  $L_0(\mathbb{R}^n)$ and local $C^{1,1}$ regularity on an open set.
- `PaperLib.PDE.logLaplacianPVTrunc`, `PaperLib.PDE.logLaplacianPV`, `PaperLib.PDE.logLaplacian`:
  truncated singular integral, Cauchy principal value $(-\Delta)^L$, and full operator $L_\Delta$.
- `PaperLib.PDE.tendsto_logLaplacianPVTrunc`, `PaperLib.PDE.logLaplacianPV_eq_decomp`:
  existence of the principal-value limit and symmetric second-difference decomposition for
  $u \in L_0 \cap C^{1,1}_{\mathrm{loc}}(U)$.
- `PaperLib.PDE.logLaplacianPV_add`, `PaperLib.PDE.logLaplacianPV_sub`,
  `PaperLib.PDE.logLaplacianPV_const_mul`, `PaperLib.PDE.logLaplacian_add`,
  `PaperLib.PDE.logLaplacian_sub`, `PaperLib.PDE.logLaplacian_const_mul`: linearity of
  $(-\Delta)^L$ and $L_\Delta$.
- `PaperLib.PDE.logLaplacianPV_comp_affineIsometry`,
  `PaperLib.PDE.logLaplacian_comp_affineIsometry`: Euclidean affine isometry equivariance.

## References

- H. Chen and T. Weth, *The Dirichlet problem for the logarithmic Laplacian*, Comm. Partial
  Differential Equations **44** (2019), 1100–1139, doi:10.1080/03605302.2019.1611851.
- S. Jarohs, A. Saldaña, and T. Weth, *A new look at the fractional Poisson problem via the
  logarithmic Laplacian*, J. Funct. Anal. **279** (2020), 108732,
  doi:10.1016/j.jfa.2020.108732.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Normalization constant and spectral shift -/

section Constants

/-- Normalization constant $C_n = \pi^{-n/2} \Gamma(n/2)$ of the logarithmic Laplacian on
$\mathbb{R}^n$. -/
def logLaplacianConst (n : ℕ) : ℝ :=
  Real.pi ^ (-(n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)

/-- Definitional unfolding of `logLaplacianConst`. -/
theorem logLaplacianConst_def (n : ℕ) :
    logLaplacianConst n = Real.pi ^ (-(n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
  rfl

/-- The normalization constant $C_n$ is strictly positive for every $n \ge 1$. -/
theorem logLaplacianConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < logLaplacianConst n := by
  rw [logLaplacianConst_def]
  have hn' : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hn')

/-- For $n = 1$, $C_1 = 1$. -/
theorem logLaplacianConst_one : logLaplacianConst 1 = 1 := by
  rw [logLaplacianConst_def]
  simp only [Nat.cast_one, Real.Gamma_one_half_eq]
  rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg Real.pi_pos.le, Real.sqrt_eq_rpow]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos Real.pi_pos _).ne'

/-- Relation between $C_n$ and the unit-ball Lebesgue volume:
$C_n \cdot (n \cdot |B_1(0)|) = 2$ for every $n \ge 1$. -/
theorem logLaplacianConst_mul_dim_volume_ball_one {n : ℕ} (hn : 1 ≤ n) :
    logLaplacianConst n * ((n : ℝ) *
      MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [logLaplacianConst_def, MeasureTheory.measureReal_def, EuclideanSpace.volume_ball]
  have hpi : 0 < Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by positivity
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
  rw [ENNReal.toReal_ofReal hpi.le]
  have hn' : ((n : ℝ) / 2) ≠ 0 := by positivity
  have hgam : Real.Gamma ((n : ℝ) / 2 + 1) = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) :=
    Real.Gamma_add_one hn'
  have hsqrt : Real.sqrt Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have hpi_pow : Real.pi ^ (-(n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add Real.pi_pos, show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hgam_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hgam, hsqrt]
  calc (Real.pi ^ (-(n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)) *
        ((n : ℝ) * (Real.pi ^ ((n : ℝ) / 2) / ((n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2))))
    = (Real.pi ^ (-(n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2)) *
        (Real.Gamma ((n : ℝ) / 2) * (n : ℝ) / ((n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2))) := by ring
    _ = 1 * 2 := by rw [hpi_pow]; congr 1; field_simp [hn', hgam_ne]
    _ = 2 := one_mul 2

/-- Zero-order spectral shift $\rho_n = 2 \log 2 + \psi(n/2) - \gamma$ of the logarithmic
Laplacian on $\mathbb{R}^n$. -/
def logLaplacianShift (n : ℕ) : ℝ :=
  2 * Real.log 2 + Real.digamma ((n : ℝ) / 2) - Real.eulerMascheroniConstant

/-- Definitional unfolding of `logLaplacianShift`. -/
theorem logLaplacianShift_def (n : ℕ) :
    logLaplacianShift n =
      2 * Real.log 2 + Real.digamma ((n : ℝ) / 2) - Real.eulerMascheroniConstant := by
  rfl

/-- On $\{n \in \mathbb{N} \mid 1 \le n\}$, $n \mapsto \rho_n$ is strictly increasing. -/
theorem strictMonoOn_logLaplacianShift :
    StrictMonoOn logLaplacianShift {n : ℕ | 1 ≤ n} := by
  intro m hm n hn hmn
  rw [logLaplacianShift_def, logLaplacianShift_def]
  have hm' : (0 : ℝ) < (m : ℝ) / 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hn' : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlt : (m : ℝ) / 2 < (n : ℝ) / 2 := by
    have : (m : ℝ) < n := by exact_mod_cast hmn
    linarith
  have hdig := Real.strictMonoOn_digamma_Ioi hm' hn' hlt
  linarith

/-- Digamma value $\psi(1/2) = -\gamma - 2 \log 2$, obtained from the Gauss integral
representation of `Real.digamma`. -/
theorem digamma_one_half :
    Real.digamma (1 / 2) = -Real.eulerMascheroniConstant - 2 * Real.log 2 := by
  have hdiff := Real.digamma_sub_digamma_eq_integral (x := 1 / 2) (y := 1) (by norm_num) one_pos
  have hanti : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-(s / 2))))
        ((Real.exp (-(1 / 2) * t) - Real.exp (-1 * t)) / (1 - Real.exp (-t))) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hpos : 0 < 1 + Real.exp (-(t / 2)) := by positivity
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s / 2)) (-(1 / 2)) t :=
      ((hasDerivAt_id t).div_const 2).neg
    have h1e : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s / 2)))
        (Real.exp (-(t / 2)) * (-(1 / 2))) t :=
      (Real.hasDerivAt_exp _).comp t h1
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-(s / 2)))
        (Real.exp (-(t / 2)) * (-(1 / 2))) t := by
      simpa using h1e.const_add (1 : ℝ)
    have h3 : HasDerivAt (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-(s / 2))))
        (-2 * ((Real.exp (-(t / 2)) * (-(1 / 2))) / (1 + Real.exp (-(t / 2))))) t :=
      (h2.log hpos.ne').const_mul (-2)
    refine h3.congr_deriv ?_
    have hsq : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hfac : 1 - Real.exp (-t) = (1 - Real.exp (-(t / 2))) * (1 + Real.exp (-(t / 2))) := by
      linarith [hsq]
    have hnum : Real.exp (-(1 / 2) * t) - Real.exp (-1 * t) =
        Real.exp (-(t / 2)) * (1 - Real.exp (-(t / 2))) := by
      have h1' : -(1 / 2 : ℝ) * t = -(t / 2) := by ring
      have h2' : (-1 : ℝ) * t = -t := by ring
      rw [h1', h2']
      linarith [hsq]
    rw [hnum, hfac]
    have hsub_ne : 1 - Real.exp (-(t / 2)) ≠ 0 := by
      have : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    field_simp [hpos.ne', hsub_ne]
  have hint : IntegrableOn
      (fun t : ℝ ↦ (Real.exp (-(1 / 2) * t) - Real.exp (-1 * t)) / (1 - Real.exp (-t)))
      (Ioi 0) :=
    Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi (x := 1 / 2) (y := 1) (by norm_num) one_pos
  have htend0 : Tendsto (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-(s / 2))))
      (𝓝[>] (0 : ℝ)) (𝓝 (-2 * Real.log 2)) := by
    have hc : Continuous (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-(s / 2)))) := by
      refine continuous_const.mul (Continuous.log ?_ fun s ↦ by positivity)
      exact continuous_const.add (Real.continuous_exp.comp (continuous_id.div_const 2).neg)
    have hval : -2 * Real.log (1 + Real.exp (-(0 / 2 : ℝ))) = -2 * Real.log 2 := by norm_num
    rw [← hval]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htendInf : Tendsto (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-(s / 2))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ -(s / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h2 : Tendsto (fun s : ℝ ↦ 1 + Real.exp (-(s / 2))) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp h1)
    have h3 : Tendsto (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-(s / 2))))
        atTop (𝓝 (-2 * Real.log (1 + 0))) :=
      ((Real.continuousAt_log (by norm_num)).tendsto.comp h2).const_mul (-2)
    simpa using h3
  have hanti_ioi : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-(s / 2))))
        ((Real.exp (-(1 / 2) * t) - Real.exp (-1 * t)) / (1 - Real.exp (-t))) t := hanti
  have hcont0 : ContinuousWithinAt (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-(s / 2))))
      (Ici (0 : ℝ)) 0 := by
    have hc : Continuous (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-(s / 2)))) := by
      refine continuous_const.mul (Continuous.log ?_ fun s ↦ by positivity)
      exact continuous_const.add (Real.continuous_exp.comp (continuous_id.div_const 2).neg)
    exact hc.continuousAt.continuousWithinAt
  have heval : ∫ t in Ioi (0 : ℝ),
      (Real.exp (-(1 / 2) * t) - Real.exp (-1 * t)) / (1 - Real.exp (-t)) =
      0 - (-2 * Real.log (1 + Real.exp (-(0 / 2 : ℝ)))) :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hanti_ioi hint htendInf
  rw [show (0 : ℝ) - (-2 * Real.log (1 + Real.exp (-(0 / 2 : ℝ)))) = 2 * Real.log 2 by norm_num]
    at heval
  rw [heval, Real.digamma_one] at hdiff
  linarith

/-- In dimension $n = 1$, $\rho_1 = -2 \gamma$. -/
theorem logLaplacianShift_one : logLaplacianShift 1 = -2 * Real.eulerMascheroniConstant := by
  rw [logLaplacianShift_def]
  simp only [Nat.cast_one]
  rw [digamma_one_half]
  ring

/-- In dimension $n = 1$, $\rho_1 < 0$. -/
theorem logLaplacianShift_one_neg : logLaplacianShift 1 < 0 := by
  rw [logLaplacianShift_one]
  linarith [Real.one_half_lt_eulerMascheroniConstant]

/-- In dimension $n = 2$, $\rho_2 = 2 (\log 2 - \gamma)$. -/
theorem logLaplacianShift_two :
    logLaplacianShift 2 = 2 * (Real.log 2 - Real.eulerMascheroniConstant) := by
  rw [logLaplacianShift_def]
  norm_num [Real.digamma_one]
  ring

/-- In dimension $n \ge 2$, the spectral shift $\rho_n$ is strictly positive. -/
theorem logLaplacianShift_pos {n : ℕ} (hn : 2 ≤ n) : 0 < logLaplacianShift n := by
  have h2 : 0 < logLaplacianShift 2 := by
    rw [logLaplacianShift_two]
    linarith [Real.log_two_gt_d9, Real.eulerMascheroniConstant_lt_two_thirds]
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact h2
  · have hm1 : (1 : ℕ) ≤ 2 := by omega
    have hn1 : 1 ≤ n := by omega
    exact h2.trans (strictMonoOn_logLaplacianShift hm1 hn1 hlt)

end Constants

/-! ### Weighted tail space, local $C^{1,1}$ regularity, and pointwise operator -/

section Operator

variable {n : ℕ}

local notation "ℝ^[" m "]" => EuclideanSpace ℝ (Fin m)

/-- A function $u : \mathbb{R}^n \to \mathbb{R}$ belongs to the logarithmic tail space
$L_0(\mathbb{R}^n)$ if $y \mapsto u(y) / (1 + \|y\|^n)$ is Lebesgue integrable on $\mathbb{R}^n$. -/
def InLogTailSpace (u : ℝ^[n] → ℝ) : Prop :=
  Integrable (fun y : ℝ^[n] ↦ u y / (1 + ‖y‖ ^ n)) volume

/-- Characterization of `InLogTailSpace`. -/
@[grind =]
theorem inLogTailSpace_iff {u : ℝ^[n] → ℝ} :
    InLogTailSpace u ↔ Integrable (fun y : ℝ^[n] ↦ u y / (1 + ‖y‖ ^ n)) volume := Iff.rfl

/-- The zero function belongs to $L_0(\mathbb{R}^n)$. -/
@[simp]
theorem inLogTailSpace_zero : InLogTailSpace (0 : ℝ^[n] → ℝ) := by
  simp [InLogTailSpace]

/-- Congruence a.e. preserves membership in $L_0(\mathbb{R}^n)$. -/
theorem InLogTailSpace.congr_ae {u v : ℝ^[n] → ℝ} (hu : InLogTailSpace u) (h : u =ᵐ[volume] v) :
    InLogTailSpace v := by
  rw [inLogTailSpace_iff] at hu ⊢
  exact hu.congr (h.mono fun y hy ↦ by simp [hy])

/-- $L_0(\mathbb{R}^n)$ is closed under addition. -/
theorem InLogTailSpace.add {u v : ℝ^[n] → ℝ} (hu : InLogTailSpace u) (hv : InLogTailSpace v) :
    InLogTailSpace (fun y ↦ u y + v y) := by
  rw [inLogTailSpace_iff] at hu hv ⊢
  refine (hu.add hv).congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  exact (add_div (u y) (v y) (1 + ‖y‖ ^ n)).symm

/-- $L_0(\mathbb{R}^n)$ is closed under negation. -/
theorem InLogTailSpace.neg {u : ℝ^[n] → ℝ} (hu : InLogTailSpace u) :
    InLogTailSpace (fun y ↦ -u y) := by
  rw [inLogTailSpace_iff] at hu ⊢
  refine hu.neg.congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.neg_apply]
  exact (neg_div (1 + ‖y‖ ^ n) (u y)).symm

/-- $L_0(\mathbb{R}^n)$ is closed under subtraction. -/
theorem InLogTailSpace.sub {u v : ℝ^[n] → ℝ} (hu : InLogTailSpace u) (hv : InLogTailSpace v) :
    InLogTailSpace (fun y ↦ u y - v y) := by
  rw [inLogTailSpace_iff] at hu hv ⊢
  refine (hu.sub hv).congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.sub_apply]
  exact (sub_div (u y) (v y) (1 + ‖y‖ ^ n)).symm

/-- $L_0(\mathbb{R}^n)$ is closed under scalar multiplication. -/
theorem InLogTailSpace.const_mul {u : ℝ^[n] → ℝ} (hu : InLogTailSpace u) (c : ℝ) :
    InLogTailSpace (fun y ↦ c * u y) := by
  rw [inLogTailSpace_iff] at hu ⊢
  simpa [mul_div_assoc] using hu.const_mul c

/-- Any $u \in L_0(\mathbb{R}^n)$ is a.e. strongly measurable with respect to Lebesgue measure. -/
theorem InLogTailSpace.aestronglyMeasurable {u : ℝ^[n] → ℝ} (hu : InLogTailSpace u) :
    AEStronglyMeasurable u volume := by
  rw [inLogTailSpace_iff] at hu
  have hprod : AEStronglyMeasurable
      (fun y : ℝ^[n] ↦ (u y / (1 + ‖y‖ ^ n)) * (1 + ‖y‖ ^ n)) volume :=
    hu.aestronglyMeasurable.mul
      (continuous_const.add (continuous_norm.pow n)).aestronglyMeasurable
  have heq : (fun y : ℝ^[n] ↦ (u y / (1 + ‖y‖ ^ n)) * (1 + ‖y‖ ^ n)) = u := by
    ext y; exact div_mul_cancel₀ _ (by positivity)
  rwa [heq] at hprod

/-- Composition with a Euclidean affine isometry preserves $L_0(\mathbb{R}^n)$. -/
theorem InLogTailSpace.comp_affineIsometry {u : ℝ^[n] → ℝ} (hu : InLogTailSpace u)
    (T : ℝ^[n] ≃ᵃⁱ[ℝ] ℝ^[n]) :
    InLogTailSpace (u ∘ T) := by
  have hmeas_u : AEStronglyMeasurable u volume := hu.aestronglyMeasurable
  have hu' : Integrable (fun y : ℝ^[n] ↦ u y / (1 + ‖y‖ ^ n)) volume := hu
  have hpres : MeasurePreserving T volume volume := T.measurePreserving
  have hcomp : Integrable (fun y : ℝ^[n] ↦ u (T y) / (1 + ‖T y‖ ^ n)) volume :=
    (hpres.integrable_comp_emb T.toHomeomorph.measurableEmbedding).mpr hu'
  have hbound : ∃ C > 0, ∀ y : ℝ^[n], (1 + ‖T y‖ ^ n) / (1 + ‖y‖ ^ n) ≤ C := by
    let C : ℝ := 1 + 2 ^ n * (‖T 0‖ ^ n + 1)
    refine ⟨C, by positivity, fun y ↦ ?_⟩
    have hny : ‖T y‖ ≤ ‖T 0‖ + ‖y‖ := by
      calc ‖T y‖ = ‖(T y - T 0) + T 0‖ := by abel_nf
        _ ≤ ‖T y - T 0‖ + ‖T 0‖ := norm_add_le _ _
        _ = ‖y‖ + ‖T 0‖ := by
          rw [← dist_eq_norm, T.dist_map, dist_zero_right]
        _ = ‖T 0‖ + ‖y‖ := add_comm _ _
    have hpow : ‖T y‖ ^ n ≤ 2 ^ n * (‖T 0‖ ^ n + ‖y‖ ^ n) := by
      calc ‖T y‖ ^ n ≤ (‖T 0‖ + ‖y‖) ^ n := pow_le_pow_left₀ (norm_nonneg _) hny n
        _ ≤ (2 * max ‖T 0‖ ‖y‖) ^ n := by
          gcongr; linarith [le_max_left ‖T 0‖ ‖y‖, le_max_right ‖T 0‖ ‖y‖]
        _ = 2 ^ n * (max ‖T 0‖ ‖y‖) ^ n := mul_pow _ _ _
        _ ≤ 2 ^ n * (‖T 0‖ ^ n + ‖y‖ ^ n) := by
          gcongr
          rcases le_total ‖T 0‖ ‖y‖ with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg (T 0)) n]
          · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg y) n]
    have hden : 0 < 1 + ‖y‖ ^ n := by positivity
    rw [div_le_iff₀ hden]
    have h0 : 0 ≤ ‖y‖ ^ n := pow_nonneg (norm_nonneg y) n
    have h2 : 0 ≤ (2 : ℝ) ^ n * ‖T 0‖ ^ n * ‖y‖ ^ n := by positivity
    have h3 : 0 ≤ (2 : ℝ) ^ n := by positivity
    have h1 : 1 + 2 ^ n * ‖T 0‖ ^ n + 2 ^ n * ‖y‖ ^ n ≤
        (1 + 2 ^ n * (‖T 0‖ ^ n + 1)) * (1 + ‖y‖ ^ n) := by nlinarith
    linarith
  obtain ⟨C, hC_pos, hC⟩ := hbound
  have hdom : Integrable (fun y : ℝ^[n] ↦ C * (|u (T y)| / (1 + ‖T y‖ ^ n))) volume := by
    refine (hcomp.norm.const_mul C).congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖T y‖ ^ n)]
  have hmeas : AEStronglyMeasurable (fun y : ℝ^[n] ↦ u (T y) / (1 + ‖y‖ ^ n)) volume := by
    have huT : AEStronglyMeasurable (u ∘ T) volume := hmeas_u.comp_measurePreserving hpres
    have hinv : AEStronglyMeasurable (fun y : ℝ^[n] ↦ (1 + ‖y‖ ^ n)⁻¹) volume :=
      ((continuous_const.add (continuous_norm.pow n)).measurable.inv).aestronglyMeasurable
    exact (huT.mul hinv).congr (Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)
  rw [inLogTailSpace_iff]
  refine hdom.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  have h1y : 0 < 1 + ‖y‖ ^ n := by positivity
  have h1Ty : 0 < 1 + ‖T y‖ ^ n := by positivity
  change ‖u (T y) / (1 + ‖y‖ ^ n)‖ ≤ C * (|u (T y)| / (1 + ‖T y‖ ^ n))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h1y]
  have hid : |u (T y)| / (1 + ‖y‖ ^ n) =
      (|u (T y)| / (1 + ‖T y‖ ^ n)) * ((1 + ‖T y‖ ^ n) / (1 + ‖y‖ ^ n)) := by
    field_simp [h1y.ne', h1Ty.ne']
  rw [hid]
  calc (|u (T y)| / (1 + ‖T y‖ ^ n)) * ((1 + ‖T y‖ ^ n) / (1 + ‖y‖ ^ n))
    ≤ (|u (T y)| / (1 + ‖T y‖ ^ n)) * C := by gcongr; exact hC y
    _ = C * (|u (T y)| / (1 + ‖T y‖ ^ n)) := mul_comm _ _

/-- A function $u : \mathbb{R}^n \to \mathbb{R}$ belongs to $C^{1,1}_{\mathrm{loc}}(U)$ if it is
differentiable on $U$ and its Fréchet derivative $y \mapsto \mathrm{fderiv}\;\mathbb{R}\;u\;y$ is
locally Lipschitz on $U$. -/
def IsC11LocOn (u : ℝ^[n] → ℝ) (U : Set ℝ^[n]) : Prop :=
  DifferentiableOn ℝ u U ∧ LocallyLipschitzOn U (fderiv ℝ u)

/-- Characterization of `IsC11LocOn`. -/
@[grind =]
theorem isC11LocOn_iff {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]} :
    IsC11LocOn u U ↔ DifferentiableOn ℝ u U ∧ LocallyLipschitzOn U (fderiv ℝ u) := Iff.rfl

/-- `IsC11LocOn` is antitone in the domain set. -/
theorem IsC11LocOn.mono {u : ℝ^[n] → ℝ} {U V : Set ℝ^[n]} (hu : IsC11LocOn u U) (hVU : V ⊆ U) :
    IsC11LocOn u V :=
  ⟨hu.1.mono hVU, hu.2.mono hVU⟩

/-- On an open set $U$, any $u \in C^{1,1}_{\mathrm{loc}}(U)$ is $C^1$ on $U$. -/
theorem IsC11LocOn.contDiffOn_one {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (hu : IsC11LocOn u U) : ContDiffOn ℝ 1 u U := by
  have h1 : ContDiffOn ℝ ((0 : ℕ) + 1) u U := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hu.1, fun h ↦ by simp at h, contDiffOn_zero.mpr hu.2.continuousOn⟩
  simpa using h1

/-- On an open set $U$, $C^{1,1}_{\mathrm{loc}}(U)$ is closed under addition. -/
theorem IsC11LocOn.add {u v : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (hu : IsC11LocOn u U) (hv : IsC11LocOn v U) :
    IsC11LocOn (fun y ↦ u y + v y) U := by
  refine ⟨hu.1.add hv.1, fun x hx ↦ ?_⟩
  obtain ⟨Ku, tu, htu, hlu⟩ := hu.2 hx
  obtain ⟨Kv, tv, htv, hlv⟩ := hv.2 hx
  have hnhds : U ∩ (tu ∩ tv) ∈ 𝓝[U] x :=
    Filter.inter_mem self_mem_nhdsWithin (Filter.inter_mem htu htv)
  refine ⟨Ku + Kv, U ∩ (tu ∩ tv), hnhds, ?_⟩
  intro y hy z hz
  have hy_u : DifferentiableAt ℝ u y := hu.1.differentiableAt (hU.mem_nhds hy.1)
  have hy_v : DifferentiableAt ℝ v y := hv.1.differentiableAt (hU.mem_nhds hy.1)
  have hz_u : DifferentiableAt ℝ u z := hu.1.differentiableAt (hU.mem_nhds hz.1)
  have hz_v : DifferentiableAt ℝ v z := hv.1.differentiableAt (hU.mem_nhds hz.1)
  rw [fderiv_fun_add hy_u hy_v, fderiv_fun_add hz_u hz_v]
  calc
    edist (fderiv ℝ u y + fderiv ℝ v y) (fderiv ℝ u z + fderiv ℝ v z)
      ≤ edist (fderiv ℝ u y) (fderiv ℝ u z) + edist (fderiv ℝ v y) (fderiv ℝ v z) :=
        edist_add_add_le _ _ _ _
    _ ≤ (Ku : ℝ≥0∞) * edist y z + (Kv : ℝ≥0∞) * edist y z :=
        add_le_add (hlu hy.2.1 hz.2.1) (hlv hy.2.2 hz.2.2)
    _ = ((Ku + Kv : ℝ≥0) : ℝ≥0∞) * edist y z := by push_cast; ring

/-- On an open set $U$, $C^{1,1}_{\mathrm{loc}}(U)$ is closed under scalar multiplication. -/
theorem IsC11LocOn.const_mul {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (hu : IsC11LocOn u U) (c : ℝ) :
    IsC11LocOn (fun y ↦ c * u y) U := by
  refine ⟨hu.1.const_mul c, fun x hx ↦ ?_⟩
  obtain ⟨Ku, tu, htu, hlu⟩ := hu.2 hx
  refine ⟨‖c‖₊ * Ku, U ∩ tu, Filter.inter_mem self_mem_nhdsWithin htu, ?_⟩
  intro y hy z hz
  have hy_u : DifferentiableAt ℝ u y := hu.1.differentiableAt (hU.mem_nhds hy.1)
  have hz_u : DifferentiableAt ℝ u z := hu.1.differentiableAt (hU.mem_nhds hz.1)
  rw [fderiv_const_mul hy_u, fderiv_const_mul hz_u]
  calc
    edist (c • fderiv ℝ u y) (c • fderiv ℝ u z)
      = (‖c‖₊ : ℝ≥0∞) * edist (fderiv ℝ u y) (fderiv ℝ u z) := by
        simp [edist_dist, dist_smul₀, ENNReal.ofReal_mul, ← coe_nnNorm]
    _ ≤ (‖c‖₊ : ℝ≥0∞) * ((Ku : ℝ≥0∞) * edist y z) := by
        gcongr; exact hlu hy.2 hz.2
    _ = ((‖c‖₊ * Ku : ℝ≥0) : ℝ≥0∞) * edist y z := by push_cast; ring

/-- On an open set $U$, $C^{1,1}_{\mathrm{loc}}(U)$ is closed under subtraction. -/
theorem IsC11LocOn.sub {u v : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (hu : IsC11LocOn u U) (hv : IsC11LocOn v U) :
    IsC11LocOn (fun y ↦ u y - v y) U := by
  have hneg : IsC11LocOn (fun y ↦ (-1 : ℝ) * v y) U := hv.const_mul hU (-1)
  simpa [sub_eq_add_neg] using hu.add hU hneg

/-- On an open set $U$, $C^{1,1}_{\mathrm{loc}}(U)$ is closed under negation. -/
theorem IsC11LocOn.neg {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (hu : IsC11LocOn u U) : IsC11LocOn (fun y ↦ -u y) U := by
  simpa using hu.const_mul hU (-1)

/-- The zero function belongs to $C^{1,1}_{\mathrm{loc}}(U)$ for every $U$. -/
@[simp]
theorem isC11LocOn_zero (U : Set ℝ^[n]) : IsC11LocOn (0 : ℝ^[n] → ℝ) U := by
  refine ⟨differentiableOn_const 0, fun x hx ↦ ⟨0, U, self_mem_nhdsWithin, fun y _ z _ ↦ ?_⟩⟩
  simp

/-- Composition with a Euclidean affine isometry preserves $C^{1,1}_{\mathrm{loc}}$. -/
theorem IsC11LocOn.comp_affineIsometry {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (hu : IsC11LocOn u U) (T : ℝ^[n] ≃ᵃⁱ[ℝ] ℝ^[n]) :
    IsC11LocOn (u ∘ T) (T ⁻¹' U) := by
  have hTdiff : ∀ x : ℝ^[n], HasFDerivAt T T.linearIsometryEquiv.toContinuousLinearMap x := by
    intro x
    have hlin : (T : ℝ^[n] → ℝ^[n]) =
        fun y ↦ T.linearIsometryEquiv.toContinuousLinearMap y + T 0 := by
      funext y
      have h0 : T (y +ᵥ (0 : ℝ^[n])) = T.linearIsometryEquiv y +ᵥ T 0 := T.map_vadd (0 : ℝ^[n]) y
      simpa [vadd_eq_add] using h0
    rw [hlin]
    exact (T.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt).add_const (T 0)
  have hdiff : DifferentiableOn ℝ (u ∘ T) (T ⁻¹' U) := by
    intro x hx
    exact ((hu.1.differentiableAt (hU.mem_nhds hx)).comp x
      (hTdiff x).differentiableAt).differentiableWithinAt
  refine ⟨hdiff, fun x hx ↦ ?_⟩
  obtain ⟨K, t, ht, hlip⟩ := hu.2 hx
  have ht_nhds : t ∈ 𝓝 (T x) := by
    rwa [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at ht
  have hpre : T ⁻¹' (U ∩ t) ∈ 𝓝[T ⁻¹' U] x :=
    nhdsWithin_le_nhds
      (T.continuous.continuousAt.preimage_mem_nhds (Filter.inter_mem (hU.mem_nhds hx) ht_nhds))
  refine ⟨K, T ⁻¹' (U ∩ t), hpre, fun y hy z hz ↦ ?_⟩
  have hfy : fderiv ℝ (u ∘ T) y =
      (fderiv ℝ u (T y)).comp T.linearIsometryEquiv.toContinuousLinearMap :=
    ((hu.1.differentiableAt (hU.mem_nhds hy.1)).hasFDerivAt.comp y (hTdiff y)).fderiv
  have hfz : fderiv ℝ (u ∘ T) z =
      (fderiv ℝ u (T z)).comp T.linearIsometryEquiv.toContinuousLinearMap :=
    ((hu.1.differentiableAt (hU.mem_nhds hz.1)).hasFDerivAt.comp z (hTdiff z)).fderiv
  rw [hfy, hfz, edist_dist, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
  have hnorm_le : ‖(fderiv ℝ u (T y) - fderiv ℝ u (T z)).comp
      T.linearIsometryEquiv.toContinuousLinearMap‖ ≤ ‖fderiv ℝ u (T y) - fderiv ℝ u (T z)‖ := by
    calc ‖(fderiv ℝ u (T y) - fderiv ℝ u (T z)).comp T.linearIsometryEquiv.toContinuousLinearMap‖
      ≤ ‖fderiv ℝ u (T y) - fderiv ℝ u (T z)‖ * ‖T.linearIsometryEquiv.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ u (T y) - fderiv ℝ u (T z)‖ * 1 := by
        gcongr; exact T.linearIsometryEquiv.toLinearIsometry.norm_toContinuousLinearMap_le
      _ = ‖fderiv ℝ u (T y) - fderiv ℝ u (T z)‖ := mul_one _
  calc ENNReal.ofReal ‖(fderiv ℝ u (T y) - fderiv ℝ u (T z)).comp
          T.linearIsometryEquiv.toContinuousLinearMap‖
    ≤ ENNReal.ofReal ‖fderiv ℝ u (T y) - fderiv ℝ u (T z)‖ := ENNReal.ofReal_le_ofReal hnorm_le
    _ = edist (fderiv ℝ u (T y)) (fderiv ℝ u (T z)) := by rw [edist_dist, dist_eq_norm]
    _ ≤ (K : ℝ≥0∞) * edist (T y) (T z) := hlip hy.2 hz.2
    _ = (K : ℝ≥0∞) * edist y z := by rw [T.edist_map]

/-- The truncated singular integral $(-\Delta)^L_\varepsilon u(x)$ defining the Cauchy principal
value of the logarithmic Laplacian. -/
def logLaplacianPVTrunc (ε : ℝ) (u : ℝ^[n] → ℝ) (x : ℝ^[n]) : ℝ :=
  logLaplacianConst n *
    ∫ y in (ball x ε)ᶜ,
      ((ball x 1).indicator (fun _ ↦ u x) y - u y) / ‖x - y‖ ^ n

/-- Definitional unfolding of `logLaplacianPVTrunc`. -/
theorem logLaplacianPVTrunc_def (ε : ℝ) (u : ℝ^[n] → ℝ) (x : ℝ^[n]) :
    logLaplacianPVTrunc ε u x =
      logLaplacianConst n *
        ∫ y in (ball x ε)ᶜ,
          ((ball x 1).indicator (fun _ ↦ u x) y - u y) / ‖x - y‖ ^ n := by
  rfl

/-- The Cauchy principal value logarithmic Laplacian operator
$(-\Delta)^L u(x) = \lim_{\varepsilon \to 0^+} (-\Delta)^L_\varepsilon u(x)$. -/
def logLaplacianPV (u : ℝ^[n] → ℝ) (x : ℝ^[n]) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ logLaplacianPVTrunc ε u x)

/-- Definitional unfolding of `logLaplacianPV`. -/
theorem logLaplacianPV_def (u : ℝ^[n] → ℝ) (x : ℝ^[n]) :
    logLaplacianPV u x = limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ logLaplacianPVTrunc ε u x) := by
  rfl

/-- The full logarithmic Laplacian $L_\Delta u(x) = (-\Delta)^L u(x) + \rho_n u(x)$. -/
def logLaplacian (u : ℝ^[n] → ℝ) (x : ℝ^[n]) : ℝ :=
  logLaplacianPV u x + logLaplacianShift n * u x

/-- Definitional unfolding of `logLaplacian`. -/
theorem logLaplacian_def (u : ℝ^[n] → ℝ) (x : ℝ^[n]) :
    logLaplacian u x = logLaplacianPV u x + logLaplacianShift n * u x := by
  rfl

/-- The truncated singular integral of the zero function vanishes. -/
@[simp]
theorem logLaplacianPVTrunc_zero (ε : ℝ) (x : ℝ^[n]) :
    logLaplacianPVTrunc ε (0 : ℝ^[n] → ℝ) x = 0 := by
  simp [logLaplacianPVTrunc_def]

/-- The principal-value logarithmic Laplacian of the zero function vanishes. -/
@[simp]
theorem logLaplacianPV_zero (x : ℝ^[n]) :
    logLaplacianPV (0 : ℝ^[n] → ℝ) x = 0 := by
  simp only [logLaplacianPV_def, logLaplacianPVTrunc_zero]
  exact tendsto_const_nhds.limUnder_eq

/-- The logarithmic Laplacian of the zero function vanishes. -/
@[simp]
theorem logLaplacian_zero (x : ℝ^[n]) :
    logLaplacian (0 : ℝ^[n] → ℝ) x = 0 := by
  simp [logLaplacian_def]

/-! ### Integrability and principal-value existence -/

/-- For $u \in L_0(\mathbb{R}^n)$ and any $x \in \mathbb{R}^n$, $\varepsilon > 0$, the exterior
kernel $y \mapsto u(y) / \|x - y\|^n$ is integrable on $B_\varepsilon(x)^c$. -/
theorem integrableOn_div_norm_pow_compl_ball {u : ℝ^[n] → ℝ} (hu : InLogTailSpace u)
    (x : ℝ^[n]) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y : ℝ^[n] ↦ u y / ‖x - y‖ ^ n) (ball x ε)ᶜ volume := by
  have hC : ∃ C > 0, ∀ y ∈ (ball x ε)ᶜ, (1 + ‖y‖ ^ n) / ‖x - y‖ ^ n ≤ C := by
    let M : ℝ := 1 + 2 ^ n * (1 + ‖x‖ ^ n) / ε ^ n + 2 ^ n
    refine ⟨M, by positivity, fun y hy ↦ ?_⟩
    rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
    have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hε hy
    have hxy_pow_pos : 0 < ‖x - y‖ ^ n := pow_pos hxy_pos n
    have h1 : 1 / ‖x - y‖ ^ n ≤ 1 / ε ^ n := by gcongr
    have hyn : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le x (x - y)
    have hpow : ‖y‖ ^ n ≤ 2 ^ n * (‖x‖ ^ n + ‖x - y‖ ^ n) := by
      calc ‖y‖ ^ n ≤ (‖x‖ + ‖x - y‖) ^ n := pow_le_pow_left₀ (norm_nonneg y) hyn n
        _ ≤ (2 * max ‖x‖ ‖x - y‖) ^ n := by
          gcongr; linarith [le_max_left ‖x‖ ‖x - y‖, le_max_right ‖x‖ ‖x - y‖]
        _ = 2 ^ n * (max ‖x‖ ‖x - y‖) ^ n := mul_pow _ _ _
        _ ≤ 2 ^ n * (‖x‖ ^ n + ‖x - y‖ ^ n) := by
          gcongr
          rcases le_total ‖x‖ ‖x - y‖ with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg x) n]
          · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg (x - y)) n]
    have h2 : ‖y‖ ^ n / ‖x - y‖ ^ n ≤ 2 ^ n * ‖x‖ ^ n / ε ^ n + 2 ^ n := by
      calc ‖y‖ ^ n / ‖x - y‖ ^ n
        ≤ (2 ^ n * (‖x‖ ^ n + ‖x - y‖ ^ n)) / ‖x - y‖ ^ n := by gcongr
        _ = 2 ^ n * ‖x‖ ^ n / ‖x - y‖ ^ n + 2 ^ n := by field_simp [hxy_pow_pos.ne']
        _ ≤ 2 ^ n * ‖x‖ ^ n / ε ^ n + 2 ^ n := by gcongr
    have h1' : 1 / ε ^ n ≤ 2 ^ n / ε ^ n := by
      gcongr
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hcomb : (1 + ‖y‖ ^ n) / ‖x - y‖ ^ n = 1 / ‖x - y‖ ^ n + ‖y‖ ^ n / ‖x - y‖ ^ n :=
      add_div _ _ _
    rw [hcomb]
    have hM_eq : M = 1 + 2 ^ n / ε ^ n + 2 ^ n * ‖x‖ ^ n / ε ^ n + 2 ^ n := by
      dsimp [M]; ring
    linarith
  obtain ⟨C, hC_pos, hC_bound⟩ := hC
  have hmeas_u : AEStronglyMeasurable u (volume.restrict (ball x ε)ᶜ) :=
    hu.aestronglyMeasurable.restrict
  have hmeas : AEStronglyMeasurable (fun y : ℝ^[n] ↦ u y / ‖x - y‖ ^ n)
      (volume.restrict (ball x ε)ᶜ) := by
    have hinv : AEStronglyMeasurable (fun y : ℝ^[n] ↦ (‖x - y‖ ^ n)⁻¹)
        (volume.restrict (ball x ε)ᶜ) :=
      (((continuous_const.sub continuous_id).norm.pow n).measurable.inv).aestronglyMeasurable
    exact (hmeas_u.mul hinv).congr (Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)
  rw [inLogTailSpace_iff] at hu
  have hdom : IntegrableOn (fun y : ℝ^[n] ↦ C * (|u y| / (1 + ‖y‖ ^ n))) (ball x ε)ᶜ volume := by
    have h1 : Integrable (fun y : ℝ^[n] ↦ C * ‖u y / (1 + ‖y‖ ^ n)‖) volume :=
      hu.norm.const_mul C
    refine h1.integrableOn.congr_fun (fun y _ ↦ ?_) isOpen_ball.measurableSet.compl
    dsimp only
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ n)]
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with y hy
  have hxy_pos : 0 < ‖x - y‖ := by
    rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
    exact lt_of_lt_of_le hε hy
  have h1y : 0 < 1 + ‖y‖ ^ n := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hxy_pos n)]
  have hid : |u y| / ‖x - y‖ ^ n =
      (|u y| / (1 + ‖y‖ ^ n)) * ((1 + ‖y‖ ^ n) / ‖x - y‖ ^ n) := by
    field_simp [h1y.ne', (pow_pos hxy_pos n).ne']
  rw [hid]
  calc (|u y| / (1 + ‖y‖ ^ n)) * ((1 + ‖y‖ ^ n) / ‖x - y‖ ^ n)
    ≤ (|u y| / (1 + ‖y‖ ^ n)) * C := by gcongr; exact hC_bound y hy
    _ = C * (|u y| / (1 + ‖y‖ ^ n)) := mul_comm _ _

/-- On any annulus $B_R(x) \setminus B_\varepsilon(x)$ ($\varepsilon > 0$), the inverse power
$y \mapsto c / \|x - y\|^n$ is integrable. -/
theorem integrableOn_const_div_norm_pow_ball_diff (c : ℝ) {x : ℝ^[n]} {ε R : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y : ℝ^[n] ↦ c / ‖x - y‖ ^ n) (ball x R \ ball x ε) volume := by
  have hmeas_set : MeasurableSet (ball x R \ ball x ε) :=
    isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  have hfin : volume (ball x R \ ball x ε) < ⊤ :=
    (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
  have hdom : IntegrableOn (fun _ : ℝ^[n] ↦ |c| / ε ^ n) (ball x R \ ball x ε) volume :=
    integrableOn_const hfin.ne
  have hmeas : AEStronglyMeasurable (fun y : ℝ^[n] ↦ c / ‖x - y‖ ^ n)
      (volume.restrict (ball x R \ ball x ε)) := by
    have hinv : Measurable (fun y : ℝ^[n] ↦ (‖x - y‖ ^ n)⁻¹) :=
      ((continuous_const.sub continuous_id).norm.pow n).measurable.inv
    exact ((measurable_const.mul hinv).aestronglyMeasurable).congr
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem hmeas_set] with y hy
  have hxy : ε ≤ ‖x - y‖ := by
    have h := hy.2
    rw [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at h
    exact h
  have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hε hxy
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hxy_pos n)]
  gcongr

/-- For $u \in L_0(\mathbb{R}^n)$ and $\varepsilon > 0$, the truncated logarithmic Laplacian
integrand is integrable on $B_\varepsilon(x)^c$. -/
theorem integrableOn_logLaplacianPVTrunc_integrand {u : ℝ^[n] → ℝ} (hu : InLogTailSpace u)
    (x : ℝ^[n]) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn
      (fun y : ℝ^[n] ↦ ((ball x 1).indicator (fun _ ↦ u x) y - u y) / ‖x - y‖ ^ n)
      (ball x ε)ᶜ volume := by
  have h1 : IntegrableOn
      (fun y : ℝ^[n] ↦ (ball x 1).indicator (fun _ ↦ u x) y / ‖x - y‖ ^ n)
      (ball x ε)ᶜ volume := by
    have hset : ball x 1 ∩ (ball x ε)ᶜ = ball x 1 \ ball x ε := rfl
    have hind : (fun y : ℝ^[n] ↦ (ball x 1).indicator (fun _ ↦ u x) y / ‖x - y‖ ^ n) =
        (ball x 1).indicator (fun y ↦ u x / ‖x - y‖ ^ n) := by
      ext y
      by_cases hy : y ∈ ball x 1 <;> simp [hy]
    rw [hind, IntegrableOn, integrable_indicator_iff isOpen_ball.measurableSet,
      IntegrableOn, Measure.restrict_restrict isOpen_ball.measurableSet, hset]
    exact integrableOn_const_div_norm_pow_ball_diff (u x) hε
  have h2 := integrableOn_div_norm_pow_compl_ball hu x hε
  refine (h1.sub h2).congr_fun (fun y _ ↦ ?_) isOpen_ball.measurableSet.compl
  dsimp only [Pi.sub_apply]
  exact (sub_div ((ball x 1).indicator (fun _ ↦ u x) y) (u y) (‖x - y‖ ^ n)).symm

/-- Second-difference bound for a function with $K$-Lipschitz Fréchet derivative on $B_r(x)$:
$|2 u(x) - u(x + h) - u(x - h)| \le K \|h\|^2$ for all $h \in B_r(0)$. -/
theorem abs_second_diff_le_of_lipschitzOn_fderiv {u : ℝ^[n] → ℝ} {x : ℝ^[n]} {r : ℝ} {K : ℝ≥0}
    (hdiff : DifferentiableOn ℝ u (ball x r))
    (hlip : LipschitzOnWith K (fderiv ℝ u) (ball x r))
    {h : ℝ^[n]} (hh : h ∈ ball (0 : ℝ^[n]) r) :
    |2 * u x - u (x + h) - u (x - h)| ≤ (K : ℝ) * ‖h‖ ^ 2 := by
  have hr : ‖h‖ < r := by simpa [mem_ball, dist_eq_norm] using hh
  let g : ℝ → ℝ := fun t ↦ u (x + t • h) + u (x - t • h) - 2 * u x
  have hmem_add : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ ball x r := by
    intro t ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)
      _ = ‖h‖ := one_mul _
      _ < r := hr
  have hmem_sub : ∀ t ∈ Icc (0 : ℝ) 1, x - t • h ∈ ball x r := by
    intro t ht
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)
      _ = ‖h‖ := one_mul _
      _ < r := hr
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (fderiv ℝ u (x + t • h) h - fderiv ℝ u (x - t • h) h) t := by
    intro t ht
    have hd1 : HasFDerivAt u (fderiv ℝ u (x + t • h)) (x + t • h) :=
      (hdiff.differentiableAt (isOpen_ball.mem_nhds (hmem_add t ht))).hasFDerivAt
    have hd2 : HasFDerivAt u (fderiv ℝ u (x - t • h)) (x - t • h) :=
      (hdiff.differentiableAt (isOpen_ball.mem_nhds (hmem_sub t ht))).hasFDerivAt
    have hsmul : HasDerivAt (fun s : ℝ ↦ s • h) h t := by
      simpa using (hasDerivAt_id t).smul_const h
    have hline1 : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := hsmul.const_add x
    have hline2 : HasDerivAt (fun s : ℝ ↦ x - s • h) (-h) t := hsmul.const_sub x
    have hc1 := hd1.comp_hasDerivAt t hline1
    have hc2 := hd2.comp_hasDerivAt t hline2
    have hc := (hc1.add hc2).sub_const (2 * u x)
    refine hc.congr_deriv ?_
    simp [map_neg, sub_eq_add_neg]
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖fderiv ℝ u (x + t • h) h - fderiv ℝ u (x - t • h) h‖ ≤ 2 * (K : ℝ) * ‖h‖ ^ 2 * t := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hdiff_clm : fderiv ℝ u (x + t • h) h - fderiv ℝ u (x - t • h) h =
        (fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)) h := rfl
    rw [hdiff_clm]
    have hdist_pts : dist (x + t • h) (x - t • h) = 2 * t * ‖h‖ := by
      rw [dist_eq_norm, show x + t • h - (x - t • h) = (2 * t) • h by
        rw [mul_smul, two_smul]; abel, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [ht.1])]
    have hlip_t : ‖fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)‖ ≤
        (K : ℝ) * (2 * t * ‖h‖) := by
      have hed := hlip (hmem_add t htIcc) (hmem_sub t htIcc)
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg K),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg K) dist_nonneg)] at hed
      rwa [dist_eq_norm, hdist_pts] at hed
    calc ‖(fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)) h‖
      ≤ ‖fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ h
      _ ≤ ((K : ℝ) * (2 * t * ‖h‖)) * ‖h‖ :=
        mul_le_mul_of_nonneg_right hlip_t (norm_nonneg h)
      _ = 2 * (K : ℝ) * ‖h‖ ^ 2 * t := by ring
  have hpow_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (K : ℝ) * ‖h‖ ^ 2 * s ^ 2) (2 * (K : ℝ) * ‖h‖ ^ 2 * t) t := by
    intro t
    have h1 := ((hasDerivAt_pow 2 t).const_mul ((K : ℝ) * ‖h‖ ^ 2))
    refine h1.congr_deriv ?_
    ring
  have hupper : g 1 - (K : ℝ) * ‖h‖ ^ 2 * 1 ^ 2 ≤ g 0 - (K : ℝ) * ‖h‖ ^ 2 * 0 ^ 2 := by
    let φ : ℝ → ℝ := fun t ↦ g t - (K : ℝ) * ‖h‖ ^ 2 * t ^ 2
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt φ (fderiv ℝ u (x + t • h) h - fderiv ℝ u (x - t • h) h -
          2 * (K : ℝ) * ‖h‖ ^ 2 * t) t :=
      fun t ht ↦ (hderiv t ht).sub (hpow_deriv t)
    have hanti : AntitoneOn φ (Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hφ_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hφ_deriv t (Ioo_subset_Icc_self ht)).deriv]
        have hb := hbound t ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs] at hb
        linarith [(abs_le.mp hb).2]
    exact hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hlower : -g 1 - (K : ℝ) * ‖h‖ ^ 2 * 1 ^ 2 ≤ -g 0 - (K : ℝ) * ‖h‖ ^ 2 * 0 ^ 2 := by
    let ψ : ℝ → ℝ := fun t ↦ -g t - (K : ℝ) * ‖h‖ ^ 2 * t ^ 2
    have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt ψ (-(fderiv ℝ u (x + t • h) h - fderiv ℝ u (x - t • h) h) -
          2 * (K : ℝ) * ‖h‖ ^ 2 * t) t :=
      fun t ht ↦ (hderiv t ht).neg.sub (hpow_deriv t)
    have hanti : AntitoneOn ψ (Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hψ_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hψ_deriv t (Ioo_subset_Icc_self ht)).deriv]
        have hb := hbound t ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs] at hb
        linarith [(abs_le.mp hb).1]
    exact hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hg1 : g 1 = -(2 * u x - u (x + h) - u (x - h)) := by simp [g]; ring
  rw [hg0, hg1] at hupper hlower
  rw [abs_le]
  constructor <;> linarith

/-- On any ball $B_r(x) \subseteq U$ on which `fderiv ℝ u` is Lipschitz, the symmetric second
difference $h \mapsto (2 u(x) - u(x + h) - u(x - h)) / \|h\|^n$ is integrable on $B_r(0)$. -/
theorem integrableOn_second_diff_div_norm_pow {u : ℝ^[n] → ℝ} {x : ℝ^[n]} {r : ℝ}
    {K : ℝ≥0} (hdiff : DifferentiableOn ℝ u (ball x r))
    (hlip : LipschitzOnWith K (fderiv ℝ u) (ball x r)) :
    IntegrableOn (fun h : ℝ^[n] ↦ (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n)
      (ball (0 : ℝ^[n]) r) volume := by
  have hfinrank : Module.finrank ℝ (ℝ^[n]) = n := finrank_euclideanSpace_fin
  have hs : -(Module.finrank ℝ (ℝ^[n]) : ℝ) < (2 : ℝ) - n := by
    rw [hfinrank]; linarith
  have hnorm_int : IntegrableOn (fun h : ℝ^[n] ↦ ‖h‖ ^ ((2 : ℝ) - n))
      (ball (0 : ℝ^[n]) r) volume :=
    TauCeti.integrableOn_norm_rpow_ball hs
  have hdom : IntegrableOn (fun h : ℝ^[n] ↦ (K : ℝ) * ‖h‖ ^ ((2 : ℝ) - n))
      (ball (0 : ℝ^[n]) r) volume :=
    hnorm_int.const_mul (K : ℝ)
  have hcont_add : ContinuousOn (fun h : ℝ^[n] ↦ u (x + h)) (ball (0 : ℝ^[n]) r) := by
    refine hdiff.continuousOn.comp (continuous_const.add continuous_id).continuousOn ?_
    intro h hh; simpa [mem_ball, dist_eq_norm] using hh
  have hcont_sub : ContinuousOn (fun h : ℝ^[n] ↦ u (x - h)) (ball (0 : ℝ^[n]) r) := by
    refine hdiff.continuousOn.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro h hh; simpa [mem_ball, dist_eq_norm] using hh
  have hnum_meas : AEStronglyMeasurable (fun h : ℝ^[n] ↦ 2 * u x - u (x + h) - u (x - h))
      (volume.restrict (ball (0 : ℝ^[n]) r)) :=
    ((continuousOn_const.sub hcont_add).sub hcont_sub).aestronglyMeasurable
      isOpen_ball.measurableSet
  have hmeas : AEStronglyMeasurable
      (fun h : ℝ^[n] ↦ (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n)
      (volume.restrict (ball (0 : ℝ^[n]) r)) := by
    have hinv : AEStronglyMeasurable (fun h : ℝ^[n] ↦ (‖h‖ ^ n)⁻¹)
        (volume.restrict (ball (0 : ℝ^[n]) r)) :=
      ((continuous_norm.pow n).measurable.inv).aestronglyMeasurable
    exact (hnum_meas.mul hinv).congr (Eventually.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with h hh
  by_cases h0 : h = 0
  · subst h0
    rw [Real.norm_eq_abs, add_zero, sub_zero, show 2 * u x - u x - u x = 0 by ring,
      zero_div, abs_zero]
    positivity
  · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr h0
    have hbound := abs_second_diff_le_of_lipschitzOn_fderiv hdiff hlip hh
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hpos n)]
    calc |2 * u x - u (x + h) - u (x - h)| / ‖h‖ ^ n
      ≤ ((K : ℝ) * ‖h‖ ^ 2) / ‖h‖ ^ n := by gcongr
      _ = (K : ℝ) * (‖h‖ ^ 2 / ‖h‖ ^ n) := mul_div_assoc _ _ _
      _ = (K : ℝ) * ‖h‖ ^ ((2 : ℝ) - n) := by
        congr 1
        rw [Real.rpow_sub hpos, Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]

/-- For any $r \in (0, 1]$ and $0 < \varepsilon < r$, the truncated integral
$(-\Delta)^L_\varepsilon u(x)$ decomposes into the symmetric second-difference integral on
$B_r(0) \setminus B_\varepsilon(0)$ plus the fixed $\varepsilon$-independent outer integrals. -/
theorem logLaplacianPVTrunc_eq_decomp {u : ℝ^[n] → ℝ} (hu : InLogTailSpace u)
    {x : ℝ^[n]} {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r) (hr1 : r ≤ 1) :
    logLaplacianPVTrunc ε u x =
      logLaplacianConst n *
        ((1 / 2 : ℝ) *
            (∫ h in ball (0 : ℝ^[n]) r \ ball (0 : ℝ^[n]) ε,
              (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n)
          + (∫ y in ball x 1 \ ball x r, (u x - u y) / ‖x - y‖ ^ n)
          - (∫ y in (ball x 1)ᶜ, u y / ‖x - y‖ ^ n)) := by
  rw [logLaplacianPVTrunc_def]
  congr 1
  have hint_all := integrableOn_logLaplacianPVTrunc_integrand hu x hε
  have hsplit1 : (ball x ε)ᶜ = (ball x 1 \ ball x ε) ∪ (ball x 1)ᶜ := by
    ext y
    simp only [mem_compl_iff, mem_union, Set.mem_sdiff, mem_ball]
    by_cases h1 : dist y x < 1
    · simp [h1]
    · have : ¬ dist y x < ε := fun h ↦ h1 (lt_of_lt_of_le (lt_trans h hεr) hr1)
      simp [h1, this]
  have hdisj1 : Disjoint (ball x 1 \ ball x ε) (ball x 1)ᶜ :=
    Set.disjoint_left.mpr fun _ hy1 hy2 ↦ hy2 hy1.1
  have hsplit2 : ball x 1 \ ball x ε = (ball x r \ ball x ε) ∪ (ball x 1 \ ball x r) := by
    ext y
    simp only [mem_union, Set.mem_sdiff, mem_ball]
    constructor
    · rintro ⟨h1, hne⟩
      by_cases hr : dist y x < r
      · exact Or.inl ⟨hr, hne⟩
      · exact Or.inr ⟨h1, hr⟩
    · rintro (⟨hr, hne⟩ | ⟨h1, hnr⟩)
      · exact ⟨lt_of_lt_of_le hr hr1, hne⟩
      · exact ⟨h1, fun h ↦ hnr (lt_trans h hεr)⟩
  have hdisj2 : Disjoint (ball x r \ ball x ε) (ball x 1 \ ball x r) :=
    Set.disjoint_left.mpr fun _ hy1 hy2 ↦ hy2.2 hy1.1
  have hm_1e : MeasurableSet (ball x 1 \ ball x ε) :=
    isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  have hm_1c : MeasurableSet (ball x 1)ᶜ := isOpen_ball.measurableSet.compl
  have hm_re : MeasurableSet (ball x r \ ball x ε) :=
    isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  have hm_1r : MeasurableSet (ball x 1 \ ball x r) :=
    isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  have hint_1e : IntegrableOn
      (fun y : ℝ^[n] ↦ ((ball x 1).indicator (fun _ ↦ u x) y - u y) / ‖x - y‖ ^ n)
      (ball x 1 \ ball x ε) volume :=
    hint_all.mono_set (by rw [hsplit1]; exact subset_union_left)
  have hint_1c : IntegrableOn
      (fun y : ℝ^[n] ↦ ((ball x 1).indicator (fun _ ↦ u x) y - u y) / ‖x - y‖ ^ n)
      (ball x 1)ᶜ volume :=
    hint_all.mono_set (by rw [hsplit1]; exact subset_union_right)
  have hint_re : IntegrableOn
      (fun y : ℝ^[n] ↦ ((ball x 1).indicator (fun _ ↦ u x) y - u y) / ‖x - y‖ ^ n)
      (ball x r \ ball x ε) volume :=
    hint_1e.mono_set (by rw [hsplit2]; exact subset_union_left)
  have hint_1r : IntegrableOn
      (fun y : ℝ^[n] ↦ ((ball x 1).indicator (fun _ ↦ u x) y - u y) / ‖x - y‖ ^ n)
      (ball x 1 \ ball x r) volume :=
    hint_1e.mono_set (by rw [hsplit2]; exact subset_union_right)
  rw [hsplit1, setIntegral_union hdisj1 hm_1c hint_1e hint_1c,
    hsplit2, setIntegral_union hdisj2 hm_1r hint_re hint_1r]
  have hpiece_1c :
      ∫ y in (ball x 1)ᶜ,
        ((ball x 1).indicator (fun _ ↦ u x) y - u y) / ‖x - y‖ ^ n =
      -(∫ y in (ball x 1)ᶜ, u y / ‖x - y‖ ^ n) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hm_1c fun y hy ↦ ?_
    simp [indicator_of_notMem hy, neg_div]
  have hpiece_1r :
      ∫ y in ball x 1 \ ball x r,
        ((ball x 1).indicator (fun _ ↦ u x) y - u y) / ‖x - y‖ ^ n =
      ∫ y in ball x 1 \ ball x r, (u x - u y) / ‖x - y‖ ^ n := by
    refine setIntegral_congr_fun hm_1r fun y hy ↦ ?_
    simp [indicator_of_mem hy.1]
  have hpiece_re :
      ∫ y in ball x r \ ball x ε,
        ((ball x 1).indicator (fun _ ↦ u x) y - u y) / ‖x - y‖ ^ n =
      (1 / 2 : ℝ) *
        ∫ h in ball (0 : ℝ^[n]) r \ ball (0 : ℝ^[n]) ε,
          (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n := by
    have hsimp :
        ∫ y in ball x r \ ball x ε,
          ((ball x 1).indicator (fun _ ↦ u x) y - u y) / ‖x - y‖ ^ n =
        ∫ y in ball x r \ ball x ε, (u x - u y) / ‖x - y‖ ^ n := by
      refine setIntegral_congr_fun hm_re fun y hy ↦ ?_
      have hy1 : y ∈ ball x 1 := mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy.1) hr1)
      simp [indicator_of_mem hy1]
    rw [hsimp]
    let S : Set ℝ^[n] := ball (0 : ℝ^[n]) r \ ball (0 : ℝ^[n]) ε
    have hS_meas : MeasurableSet S := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
    have hpre_add : (fun h : ℝ^[n] ↦ x + h) ⁻¹' (ball x r \ ball x ε) = S := by
      ext h; simp [S, mem_ball, dist_eq_norm]
    have hpre_sub : (fun h : ℝ^[n] ↦ x - h) ⁻¹' (ball x r \ ball x ε) = S := by
      ext h; simp [S, mem_ball, dist_eq_norm]
    have hI_add :
        ∫ y in ball x r \ ball x ε, (u x - u y) / ‖x - y‖ ^ n =
        ∫ h in S, (u x - u (x + h)) / ‖h‖ ^ n := by
      have hpres := measurePreserving_add_left volume x
      have h := hpres.setIntegral_preimage_emb (measurableEmbedding_addLeft x)
        (fun y : ℝ^[n] ↦ (u x - u y) / ‖x - y‖ ^ n) (ball x r \ ball x ε)
      rw [hpre_add] at h
      rw [← h]
      refine setIntegral_congr_fun hS_meas fun h _ ↦ ?_
      simp [sub_add_cancel_left]
    have hI_sub :
        ∫ y in ball x r \ ball x ε, (u x - u y) / ‖x - y‖ ^ n =
        ∫ h in S, (u x - u (x - h)) / ‖h‖ ^ n := by
      have hpres : MeasurePreserving (fun h : ℝ^[n] ↦ x - h) volume volume :=
        volume.measurePreserving_sub_left x
      have h := hpres.setIntegral_preimage_emb (measurableEmbedding_subLeft x)
        (fun y : ℝ^[n] ↦ (u x - u y) / ‖x - y‖ ^ n) (ball x r \ ball x ε)
      rw [hpre_sub] at h
      rw [← h]
      refine setIntegral_congr_fun hS_meas fun h _ ↦ ?_
      simp [sub_sub_cancel]
    have hint_f : IntegrableOn (fun y : ℝ^[n] ↦ (u x - u y) / ‖x - y‖ ^ n)
        (ball x r \ ball x ε) volume := by
      refine hint_re.congr_fun (fun y hy ↦ ?_) hm_re
      have hy1 : y ∈ ball x 1 := mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy.1) hr1)
      simp [indicator_of_mem hy1]
    have hint_add : IntegrableOn (fun h : ℝ^[n] ↦ (u x - u (x + h)) / ‖h‖ ^ n) S volume := by
      have h := (measurePreserving_add_left volume x).integrableOn_comp_preimage
        (measurableEmbedding_addLeft x) (s := ball x r \ ball x ε)
        (f := fun y : ℝ^[n] ↦ (u x - u y) / ‖x - y‖ ^ n) |>.mpr hint_f
      rw [hpre_add] at h
      exact h.congr_fun (fun y _ ↦ by simp [Function.comp, sub_add_cancel_left]) hS_meas
    have hint_sub : IntegrableOn (fun h : ℝ^[n] ↦ (u x - u (x - h)) / ‖h‖ ^ n) S volume := by
      have h := (volume.measurePreserving_sub_left x).integrableOn_comp_preimage
        (measurableEmbedding_subLeft x) (s := ball x r \ ball x ε)
        (f := fun y : ℝ^[n] ↦ (u x - u y) / ‖x - y‖ ^ n) |>.mpr hint_f
      rw [hpre_sub] at h
      exact h.congr_fun (fun y _ ↦ by simp [Function.comp, sub_sub_cancel]) hS_meas
    have hsum :
        2 * ∫ y in ball x r \ ball x ε, (u x - u y) / ‖x - y‖ ^ n =
        ∫ h in S, (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n := by
      calc 2 * ∫ y in ball x r \ ball x ε, (u x - u y) / ‖x - y‖ ^ n
        = (∫ y in ball x r \ ball x ε, (u x - u y) / ‖x - y‖ ^ n) +
            (∫ y in ball x r \ ball x ε, (u x - u y) / ‖x - y‖ ^ n) := two_mul _
        _ = (∫ h in S, (u x - u (x + h)) / ‖h‖ ^ n) +
            (∫ h in S, (u x - u (x - h)) / ‖h‖ ^ n) := by rw [← hI_add, ← hI_sub]
        _ = ∫ h in S, ((u x - u (x + h)) / ‖h‖ ^ n + (u x - u (x - h)) / ‖h‖ ^ n) :=
            (integral_add hint_add hint_sub).symm
        _ = ∫ h in S, (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n := by
            refine setIntegral_congr_fun hS_meas fun h _ ↦ ?_
            ring
    linarith
  rw [hpiece_re, hpiece_1r, hpiece_1c]
  ring

/-- Existence of the Cauchy principal value limit for $u \in L_0(\mathbb{R}^n) \cap
C^{1,1}_{\mathrm{loc}}(U)$ at $x \in U$: given $r \in (0, 1]$ such that $u$ is differentiable and
`fderiv ℝ u` is Lipschitz on $B_r(x)$, $(-\Delta)^L_\varepsilon u(x)$ converges as
$\varepsilon \to 0^+$ to the explicit symmetric second-difference decomposition. -/
theorem tendsto_logLaplacianPVTrunc_of_ball (hn : 1 ≤ n) {u : ℝ^[n] → ℝ} (hu : InLogTailSpace u)
    {x : ℝ^[n]} {r : ℝ} {K : ℝ≥0} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hdiff : DifferentiableOn ℝ u (ball x r))
    (hlip : LipschitzOnWith K (fderiv ℝ u) (ball x r)) :
    Tendsto (fun ε ↦ logLaplacianPVTrunc ε u x) (𝓝[>] (0 : ℝ))
      (𝓝 (logLaplacianConst n *
        ((1 / 2 : ℝ) *
            (∫ h in ball (0 : ℝ^[n]) r, (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n)
          + (∫ y in ball x 1 \ ball x r, (u x - u y) / ‖x - y‖ ^ n)
          - (∫ y in (ball x 1)ᶜ, u y / ‖x - y‖ ^ n)))) := by
  let g : ℝ^[n] → ℝ := fun h ↦ (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n
  have hg_int : IntegrableOn g (ball (0 : ℝ^[n]) r) volume :=
    integrableOn_second_diff_div_norm_pow hdiff hlip
  have hinner :
      Tendsto (fun ε : ℝ ↦ ∫ h in ball (0 : ℝ^[n]) r \ ball (0 : ℝ^[n]) ε, g h)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ h in ball (0 : ℝ^[n]) r, g h)) := by
    have heq : ∀ ε : ℝ,
        ∫ h in ball (0 : ℝ^[n]) r \ ball (0 : ℝ^[n]) ε, g h =
        ∫ h in ball (0 : ℝ^[n]) r, (ball (0 : ℝ^[n]) ε)ᶜ.indicator g h := by
      intro ε
      have hset : ball (0 : ℝ^[n]) r \ ball (0 : ℝ^[n]) ε =
          ball (0 : ℝ^[n]) r ∩ (ball (0 : ℝ^[n]) ε)ᶜ := rfl
      rw [hset, ← setIntegral_indicator isOpen_ball.measurableSet.compl]
    simp_rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence (fun h ↦ ‖g h‖) ?_ ?_ hg_int.norm ?_
    · exact Eventually.of_forall fun ε ↦
        hg_int.aestronglyMeasurable.indicator isOpen_ball.measurableSet.compl
    · refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun h ↦ ?_
      by_cases hh : h ∈ (ball (0 : ℝ^[n]) ε)ᶜ
      · simp [indicator_of_mem hh]
      · simp [indicator_of_notMem hh]
    · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have : Nontrivial (ℝ^[n]) :=
        ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
          have := congrArg (fun v : ℝ^[n] ↦ v ⟨0, by omega⟩) h
          simp at this⟩⟩
      have : NullSingletonClass (volume : Measure (ℝ^[n])) := inferInstance
      have hzero : volume ({(0 : ℝ^[n])} : Set ℝ^[n]) = 0 := measure_singleton 0
      have hae : ∀ᵐ h ∂(volume.restrict (ball (0 : ℝ^[n]) r)), h ≠ 0 := by
        have h1 : ∀ᵐ h ∂volume, h ≠ (0 : ℝ^[n]) := by
          rw [ae_iff]; simp [hzero]
        exact ae_restrict_of_ae h1
      filter_upwards [hae] with h hh
      have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
      have hnot : h ∈ (ball (0 : ℝ^[n]) ε)ᶜ := by
        simp [mem_compl_iff, mem_ball, dist_eq_norm, not_lt, hε.2.le]
      simp [indicator_of_mem hnot]
  have hcomb : Tendsto (fun ε : ℝ ↦
      logLaplacianConst n *
        ((1 / 2 : ℝ) * (∫ h in ball (0 : ℝ^[n]) r \ ball (0 : ℝ^[n]) ε, g h)
          + (∫ y in ball x 1 \ ball x r, (u x - u y) / ‖x - y‖ ^ n)
          - (∫ y in (ball x 1)ᶜ, u y / ‖x - y‖ ^ n)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (logLaplacianConst n *
        ((1 / 2 : ℝ) * (∫ h in ball (0 : ℝ^[n]) r, g h)
          + (∫ y in ball x 1 \ ball x r, (u x - u y) / ‖x - y‖ ^ n)
          - (∫ y in (ball x 1)ᶜ, u y / ‖x - y‖ ^ n)))) :=
    (((hinner.const_mul (1 / 2 : ℝ)).add tendsto_const_nhds).sub tendsto_const_nhds).const_mul
      (logLaplacianConst n)
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr0] with ε hε
  exact (logLaplacianPVTrunc_eq_decomp hu hε.1 hε.2 hr1).symm

/-- For $u \in L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(U)$ on an open set $U$ and $x \in U$,
there exists $r \in (0, 1]$ with $B_r(x) \subseteq U$ such that `fderiv ℝ u` is Lipschitz on
$B_r(x)$. -/
theorem exists_ball_lipschitzOn_fderiv {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (hu : IsC11LocOn u U) {x : ℝ^[n]} (hx : x ∈ U) :
    ∃ r > 0, r ≤ 1 ∧ ball x r ⊆ U ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ u) (ball x r) := by
  obtain ⟨K, t, ht, hlip⟩ := hu.2 hx
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at ht
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx) ht)
  let r : ℝ := min (δ / 2) 1
  have hr0 : 0 < r := lt_min (half_pos hδ) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hsub : ball x r ⊆ U ∩ t := (Metric.ball_subset_ball hrδ.le).trans hball
  exact ⟨r, hr0, hr1, hsub.trans inter_subset_left, K, hlip.mono (hsub.trans inter_subset_right)⟩

/-- For $u \in L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(U)$ on an open set $U$ and $x \in U$,
the truncated singular integral $(-\Delta)^L_\varepsilon u(x)$ converges to $(-\Delta)^L u(x)$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_logLaplacianPVTrunc (hn : 1 ≤ n) {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (huL : InLogTailSpace u) (huC : IsC11LocOn u U) {x : ℝ^[n]} (hx : x ∈ U) :
    Tendsto (fun ε ↦ logLaplacianPVTrunc ε u x) (𝓝[>] (0 : ℝ)) (𝓝 (logLaplacianPV u x)) := by
  obtain ⟨r, hr0, hr1, hsub, K, hlip⟩ := exists_ball_lipschitzOn_fderiv hU huC hx
  have ht := tendsto_logLaplacianPVTrunc_of_ball hn huL hr0 hr1 (huC.1.mono hsub) hlip
  rw [logLaplacianPV_def, ht.limUnder_eq]
  exact ht

/-- Explicit symmetric second-difference formula for $(-\Delta)^L u(x)$ on any ball $B_r(x)$
($0 < r \le 1$) where $u$ is differentiable with Lipschitz Fréchet derivative. -/
theorem logLaplacianPV_eq_decomp (hn : 1 ≤ n) {u : ℝ^[n] → ℝ} (hu : InLogTailSpace u)
    {x : ℝ^[n]} {r : ℝ} {K : ℝ≥0} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hdiff : DifferentiableOn ℝ u (ball x r))
    (hlip : LipschitzOnWith K (fderiv ℝ u) (ball x r)) :
    logLaplacianPV u x =
      logLaplacianConst n *
        ((1 / 2 : ℝ) *
            (∫ h in ball (0 : ℝ^[n]) r, (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n)
          + (∫ y in ball x 1 \ ball x r, (u x - u y) / ‖x - y‖ ^ n)
          - (∫ y in (ball x 1)ᶜ, u y / ‖x - y‖ ^ n)) :=
  (tendsto_logLaplacianPVTrunc_of_ball hn hu hr0 hr1 hdiff hlip).limUnder_eq

/-! ### Linearity and Euclidean affine isometry equivariance -/

/-- Additivity of the truncated singular integral. -/
theorem logLaplacianPVTrunc_add {u v : ℝ^[n] → ℝ} (hu : InLogTailSpace u) (hv : InLogTailSpace v)
    (x : ℝ^[n]) {ε : ℝ} (hε : 0 < ε) :
    logLaplacianPVTrunc ε (fun y ↦ u y + v y) x =
      logLaplacianPVTrunc ε u x + logLaplacianPVTrunc ε v x := by
  rw [logLaplacianPVTrunc_def, logLaplacianPVTrunc_def, logLaplacianPVTrunc_def, ← mul_add]
  congr 1
  have h1 := integrableOn_logLaplacianPVTrunc_integrand hu x hε
  have h2 := integrableOn_logLaplacianPVTrunc_integrand hv x hε
  rw [← integral_add h1 h2]
  refine setIntegral_congr_fun isOpen_ball.measurableSet.compl fun y _ ↦ ?_
  by_cases hy : y ∈ ball x 1 <;> simp [hy] <;> ring

/-- Scaling homogeneity of the truncated singular integral. -/
theorem logLaplacianPVTrunc_const_mul {u : ℝ^[n] → ℝ} (c : ℝ) (x : ℝ^[n]) (ε : ℝ) :
    logLaplacianPVTrunc ε (fun y ↦ c * u y) x = c * logLaplacianPVTrunc ε u x := by
  rw [logLaplacianPVTrunc_def, logLaplacianPVTrunc_def]
  have hfun : (fun y : ℝ^[n] ↦ ((ball x 1).indicator (fun _ ↦ c * u x) y - c * u y) / ‖x - y‖ ^ n) =
      fun y : ℝ^[n] ↦ c * (((ball x 1).indicator (fun _ ↦ u x) y - u y) / ‖x - y‖ ^ n) := by
    ext y
    by_cases hy : y ∈ ball x 1 <;> simp [hy] <;> ring
  rw [hfun, integral_const_mul]
  ring

/-- Additivity of $(-\Delta)^L$ on $L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(U)$. -/
theorem logLaplacianPV_add (hn : 1 ≤ n) {u v : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (huL : InLogTailSpace u) (hvL : InLogTailSpace v)
    (huC : IsC11LocOn u U) (hvC : IsC11LocOn v U) {x : ℝ^[n]} (hx : x ∈ U) :
    logLaplacianPV (fun y ↦ u y + v y) x = logLaplacianPV u x + logLaplacianPV v x := by
  have ht1 := tendsto_logLaplacianPVTrunc hn hU huL huC hx
  have ht2 := tendsto_logLaplacianPVTrunc hn hU hvL hvC hx
  have ht12 := (ht1.add ht2).congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (logLaplacianPVTrunc_add huL hvL x hε).symm)
  exact ht12.limUnder_eq

/-- Scaling homogeneity of $(-\Delta)^L$ on $L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(U)$. -/
theorem logLaplacianPV_const_mul (hn : 1 ≤ n) {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (huL : InLogTailSpace u) (huC : IsC11LocOn u U) (c : ℝ) {x : ℝ^[n]} (hx : x ∈ U) :
    logLaplacianPV (fun y ↦ c * u y) x = c * logLaplacianPV u x := by
  have ht := (tendsto_logLaplacianPVTrunc hn hU huL huC hx).const_mul c
  have htc : Tendsto (fun ε ↦ logLaplacianPVTrunc ε (fun y ↦ c * u y) x) (𝓝[>] (0 : ℝ))
      (𝓝 (c * logLaplacianPV u x)) :=
    ht.congr (fun ε ↦ (logLaplacianPVTrunc_const_mul c x ε).symm)
  exact htc.limUnder_eq

/-- Subtractivity of $(-\Delta)^L$ on $L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(U)$. -/
theorem logLaplacianPV_sub (hn : 1 ≤ n) {u v : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (huL : InLogTailSpace u) (hvL : InLogTailSpace v)
    (huC : IsC11LocOn u U) (hvC : IsC11LocOn v U) {x : ℝ^[n]} (hx : x ∈ U) :
    logLaplacianPV (fun y ↦ u y - v y) x = logLaplacianPV u x - logLaplacianPV v x := by
  have hneg_L : InLogTailSpace (fun y ↦ (-1 : ℝ) * v y) := hvL.const_mul (-1)
  have hneg_C : IsC11LocOn (fun y ↦ (-1 : ℝ) * v y) U := hvC.const_mul hU (-1)
  have h1 := logLaplacianPV_add hn hU huL hneg_L huC hneg_C hx
  have h2 := logLaplacianPV_const_mul hn hU hvL hvC (-1) hx
  have hfun : (fun y ↦ u y - v y) = fun y ↦ u y + (-1 : ℝ) * v y := by ext y; ring
  rw [hfun, h1, h2]
  ring

/-- Additivity of $L_\Delta$ on $L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(U)$. -/
theorem logLaplacian_add (hn : 1 ≤ n) {u v : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (huL : InLogTailSpace u) (hvL : InLogTailSpace v)
    (huC : IsC11LocOn u U) (hvC : IsC11LocOn v U) {x : ℝ^[n]} (hx : x ∈ U) :
    logLaplacian (fun y ↦ u y + v y) x = logLaplacian u x + logLaplacian v x := by
  rw [logLaplacian_def, logLaplacian_def, logLaplacian_def,
    logLaplacianPV_add hn hU huL hvL huC hvC hx]
  ring

/-- Scaling homogeneity of $L_\Delta$ on $L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(U)$. -/
theorem logLaplacian_const_mul (hn : 1 ≤ n) {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (huL : InLogTailSpace u) (huC : IsC11LocOn u U) (c : ℝ) {x : ℝ^[n]} (hx : x ∈ U) :
    logLaplacian (fun y ↦ c * u y) x = c * logLaplacian u x := by
  rw [logLaplacian_def, logLaplacian_def, logLaplacianPV_const_mul hn hU huL huC c hx]
  ring

/-- Subtractivity of $L_\Delta$ on $L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(U)$. -/
theorem logLaplacian_sub (hn : 1 ≤ n) {u v : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hU : IsOpen U)
    (huL : InLogTailSpace u) (hvL : InLogTailSpace v)
    (huC : IsC11LocOn u U) (hvC : IsC11LocOn v U) {x : ℝ^[n]} (hx : x ∈ U) :
    logLaplacian (fun y ↦ u y - v y) x = logLaplacian u x - logLaplacian v x := by
  rw [logLaplacian_def, logLaplacian_def, logLaplacian_def,
    logLaplacianPV_sub hn hU huL hvL huC hvC hx]
  ring

/-- Euclidean affine isometry equivariance of the truncated singular integral
$(-\Delta)^L_\varepsilon (u \circ T)(x) = (-\Delta)^L_\varepsilon u(Tx)$. -/
theorem logLaplacianPVTrunc_comp_affineIsometry (ε : ℝ) (u : ℝ^[n] → ℝ)
    (T : ℝ^[n] ≃ᵃⁱ[ℝ] ℝ^[n]) (x : ℝ^[n]) :
    logLaplacianPVTrunc ε (u ∘ T) x = logLaplacianPVTrunc ε u (T x) := by
  rw [logLaplacianPVTrunc_def, logLaplacianPVTrunc_def]
  congr 1
  have hpre : T ⁻¹' (ball (T x) ε)ᶜ = (ball x ε)ᶜ := by
    ext y; simp [mem_compl_iff, mem_ball, T.dist_map]
  have h := T.measurePreserving.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding
    (fun z : ℝ^[n] ↦ ((ball (T x) 1).indicator (fun _ ↦ u (T x)) z - u z) / ‖T x - z‖ ^ n)
    (ball (T x) ε)ᶜ
  rw [hpre] at h
  rw [← h]
  refine setIntegral_congr_fun isOpen_ball.measurableSet.compl fun y _ ↦ ?_
  have hdist : ‖T x - T y‖ = ‖x - y‖ := by
    rw [← dist_eq_norm, T.dist_map, dist_eq_norm]
  have hball : T y ∈ ball (T x) 1 ↔ y ∈ ball x 1 := by
    simp [mem_ball, T.dist_map]
  by_cases hy : y ∈ ball x 1
  · simp [Function.comp, hdist, indicator_of_mem hy, indicator_of_mem (hball.mpr hy)]
  · simp [Function.comp, hdist, indicator_of_notMem hy,
      indicator_of_notMem (mt hball.mp hy)]

/-- Euclidean affine isometry equivariance of $(-\Delta)^L$. -/
theorem logLaplacianPV_comp_affineIsometry (u : ℝ^[n] → ℝ) (T : ℝ^[n] ≃ᵃⁱ[ℝ] ℝ^[n])
    (x : ℝ^[n]) :
    logLaplacianPV (u ∘ T) x = logLaplacianPV u (T x) := by
  simp only [logLaplacianPV_def, logLaplacianPVTrunc_comp_affineIsometry]

/-- Euclidean affine isometry equivariance of $L_\Delta$. -/
theorem logLaplacian_comp_affineIsometry (u : ℝ^[n] → ℝ) (T : ℝ^[n] ≃ᵃⁱ[ℝ] ℝ^[n])
    (x : ℝ^[n]) :
    logLaplacian (u ∘ T) x = logLaplacian u (T x) := by
  simp only [logLaplacian_def, logLaplacianPV_comp_affineIsometry, Function.comp_apply]

end Operator

end PaperLib.PDE
