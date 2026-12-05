module

public import PaperLib.Analysis.PDE.LogarithmicLaplacian.Defs
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Homogeneous Logarithmic Dirichlet Space and Poincaré Inequality

On a nontrivial finite-dimensional real inner product space `E` of dimension `d = finrank ℝ E ≥ 1`
and a bounded domain `Ω ⊆ E`, this module develops the natural homogeneous Dirichlet energy space
`PaperLib.PDE.LogDirichletSpace E Ω hΩ` ($\mathbb{H}(\Omega)$) associated with the logarithmic
Laplacian $L_\Delta$, following Chen–Weth (*Comm. Partial Differential Equations* 44 (2019),
1111–1131), Correa–De Pablo (*J. Math. Anal. Appl.* 461 (2018), 837–867), and Laptev–Weth
(*Anal. Math. Phys.* 11 (2021), Art. 24).

## Main declarations

* `PaperLib.PDE.logNearKernel`, `PaperLib.PDE.logFarKernel`, `PaperLib.PDE.eLogEnergy`.
* `PaperLib.PDE.LogDirichletSpace`, `PaperLib.PDE.LogDirichletSpace.nearBilinearForm`,
  `PaperLib.PDE.LogDirichletSpace.exists_norm_toLp_sq_le_nearBilinearForm`,
  `PaperLib.PDE.LogDirichletSpace.instNormedAddCommGroup`,
  `PaperLib.PDE.LogDirichletSpace.instInnerProductSpace`,
  `PaperLib.PDE.LogDirichletSpace.instCompleteSpace`, `PaperLib.PDE.LogDirichletSpace.toL2CLM`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

/-! ### 1. Near-Field and Far-Field Logarithmic Kernels -/

section Kernels

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near-field singular kernel
$k(z) = \mathbf{1}_{\{d \ge 1\}}\,\mathbf{1}_{B_1(0) \setminus \{0\}}(z) \|z\|^{-d}$
($d = \mathrm{finrank}_{\mathbb{R}} E$) of the logarithmic Laplacian, taking value `0` at
`z = 0` and when `Module.finrank ℝ E = 0`. -/
def logNearKernel (z : E) : ℝ :=
  if 0 < Module.finrank ℝ E ∧ 0 < ‖z‖ ∧ ‖z‖ < 1 then (‖z‖ ^ Module.finrank ℝ E)⁻¹ else 0

/-- Far-field bounded kernel
$j(z) = \mathbf{1}_{\{d \ge 1\}}\,\mathbf{1}_{E \setminus B_1(0)}(z) \|z\|^{-d}$
($d = \mathrm{finrank}_{\mathbb{R}} E$) of the logarithmic Laplacian, taking value `0` when
`Module.finrank ℝ E = 0`. -/
def logFarKernel (z : E) : ℝ :=
  if 0 < Module.finrank ℝ E ∧ 1 ≤ ‖z‖ then (‖z‖ ^ Module.finrank ℝ E)⁻¹ else 0

theorem logNearKernel_def (z : E) :
    logNearKernel E z =
      if 0 < Module.finrank ℝ E ∧ 0 < ‖z‖ ∧ ‖z‖ < 1 then
        (‖z‖ ^ Module.finrank ℝ E)⁻¹ else 0 := by
  rw [logNearKernel]

theorem logFarKernel_def (z : E) :
    logFarKernel E z =
      if 0 < Module.finrank ℝ E ∧ 1 ≤ ‖z‖ then (‖z‖ ^ Module.finrank ℝ E)⁻¹ else 0 := by
  rw [logFarKernel]

@[simp]
theorem logNearKernel_zero : logNearKernel E 0 = 0 := by
  rw [logNearKernel_def]
  simp

@[simp]
theorem logFarKernel_zero : logFarKernel E 0 = 0 := by
  rw [logFarKernel_def]
  simp

variable {E}

@[simp]
theorem logNearKernel_neg (z : E) : logNearKernel E (-z) = logNearKernel E z := by
  simp only [logNearKernel_def, norm_neg]

@[simp]
theorem logFarKernel_neg (z : E) : logFarKernel E (-z) = logFarKernel E z := by
  simp only [logFarKernel_def, norm_neg]

theorem logNearKernel_nonneg (z : E) : 0 ≤ logNearKernel E z := by
  rw [logNearKernel_def]
  split_ifs
  · positivity
  · exact le_rfl

theorem logFarKernel_nonneg (z : E) : 0 ≤ logFarKernel E z := by
  rw [logFarKernel_def]
  split_ifs
  · positivity
  · exact le_rfl

theorem logFarKernel_le_one (z : E) : logFarKernel E z ≤ 1 := by
  rw [logFarKernel_def]
  split_ifs with hz
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ hz.2)
  · exact zero_le_one

theorem one_le_logNearKernel [FiniteDimensional ℝ E] {z : E} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    1 ≤ logNearKernel E z := by
  have : Nontrivial E := ⟨⟨z, 0, hz0⟩⟩
  have hdim : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hz0' : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [logNearKernel_def]
  simp only [hdim, hz0', hz1, and_self, ↓reduceIte]
  have hpos : 0 < ‖z‖ ^ Module.finrank ℝ E := pow_pos hz0' _
  exact (one_le_inv₀ hpos).mpr (pow_le_one₀ (norm_nonneg z) hz1.le)

theorem logNearKernel_add_logFarKernel [FiniteDimensional ℝ E] {z : E} (hz : z ≠ 0) :
    logNearKernel E z + logFarKernel E z = (‖z‖ ^ Module.finrank ℝ E)⁻¹ := by
  have : Nontrivial E := ⟨⟨z, 0, hz⟩⟩
  have hdim : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [logNearKernel_def, logFarKernel_def]
  by_cases h : ‖z‖ < 1
  · have hn : ¬(1 ≤ ‖z‖) := not_le.mpr h
    simp only [hdim, hz0, h, and_self, hn, and_false, ↓reduceIte, add_zero]
  · have hp : 1 ≤ ‖z‖ := not_lt.mp h
    simp only [hdim, h, and_false, hp, and_self, ↓reduceIte, zero_add]

theorem logNearKernel_add_logFarKernel_of_nontrivial [FiniteDimensional ℝ E] [Nontrivial E]
    (z : E) :
    logNearKernel E z + logFarKernel E z = (‖z‖ ^ Module.finrank ℝ E)⁻¹ := by
  by_cases hz : z = 0
  · subst hz
    have hd : Module.finrank ℝ E ≠ 0 := Nat.pos_iff_ne_zero.mp Module.finrank_pos
    simp [logNearKernel_zero, logFarKernel_zero, zero_pow hd]
  · exact logNearKernel_add_logFarKernel hz

theorem measurable_logNearKernel [MeasurableSpace E] [OpensMeasurableSpace E] :
    Measurable (logNearKernel E) := by
  by_cases hdim : 0 < Module.finrank ℝ E
  · have hdef : logNearKernel E =
        fun z : E ↦
          if (0 : ℝ) < ‖z‖ ∧ ‖z‖ < 1 then (‖z‖ ^ Module.finrank ℝ E)⁻¹ else 0 := by
      funext z; rw [logNearKernel_def]; split_ifs with h1 h2 <;> simp_all
    rw [hdef]
    have hm : MeasurableSet {z : E | (0 : ℝ) < ‖z‖ ∧ ‖z‖ < 1} :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_lt continuous_norm.measurable measurable_const)
    exact Measurable.ite hm (continuous_norm.pow _).measurable.inv measurable_const
  · have hdef : logNearKernel E = fun _ : E ↦ 0 := by
      funext z; rw [logNearKernel_def]; simp [hdim]
    rw [hdef]
    exact measurable_const

theorem measurable_logFarKernel [MeasurableSpace E] [OpensMeasurableSpace E] :
    Measurable (logFarKernel E) := by
  by_cases hdim : 0 < Module.finrank ℝ E
  · have hdef : logFarKernel E =
        fun z : E ↦ if 1 ≤ ‖z‖ then (‖z‖ ^ Module.finrank ℝ E)⁻¹ else 0 := by
      funext z; rw [logFarKernel_def]; split_ifs with h1 h2 <;> simp_all
    rw [hdef]
    exact Measurable.ite (measurableSet_le measurable_const continuous_norm.measurable)
      (continuous_norm.pow _).measurable.inv measurable_const
  · have hdef : logFarKernel E = fun _ : E ↦ 0 := by
      funext z; rw [logFarKernel_def]; simp [hdim]
    rw [hdef]
    exact measurable_const

end Kernels

/-! ### 2. Auxiliary Integral and Algebraic Helpers -/

section Helpers

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ ↦ (1 : ℝ))
  simpa [mul_comm] using h

private lemma lintegral_finset_sum_ae {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : AEMeasurable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : AEMeasurable (fun x ↦ ∑ i ∈ s, f i x) μ := by
      have : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
      rw [this]
      exact Finset.aemeasurable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' hfa, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma finrank_pos_of_nontrivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] : 1 ≤ Module.finrank ℝ E :=
  Nat.succ_le_of_lt Module.finrank_pos

end Helpers

/-! ### 3. Extended Logarithmic Energy and Homogeneous Dirichlet Space $\mathbb{H}(\Omega)$ -/

section EnergySpace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Extended nonnegative near-field singular double integral
$\iint_{E \times E} (f(x) - f(y))^2 k(x - y)\,dx\,dy \in [0, \infty]$. -/
def eLogEnergy (f : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : E × E, ENNReal.ofReal ((f p.1 - f p.2) ^ 2 * logNearKernel E (p.1 - p.2))

theorem eLogEnergy_def (f : E → ℝ) :
    eLogEnergy E f =
      ∫⁻ p : E × E, ENNReal.ofReal ((f p.1 - f p.2) ^ 2 * logNearKernel E (p.1 - p.2)) := by
  rw [eLogEnergy]

variable {E}

theorem eLogEnergy_congr_ae {f g : E → ℝ} (hfg : f =ᵐ[volume] g) :
    eLogEnergy E f = eLogEnergy E g := by
  rw [eLogEnergy_def, eLogEnergy_def, Measure.volume_eq_prod E E]
  have h1 : (fun p : E × E ↦ f p.1) =ᵐ[volume.prod volume] (fun p : E × E ↦ g p.1) :=
    QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hfg
  have h2 : (fun p : E × E ↦ f p.2) =ᵐ[volume.prod volume] (fun p : E × E ↦ g p.2) :=
    QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd hfg
  refine lintegral_congr_ae ?_
  filter_upwards [h1, h2] with p hp1 hp2
  simp only [hp1, hp2]

@[simp]
theorem eLogEnergy_zero : eLogEnergy E (0 : E → ℝ) = 0 := by
  simp [eLogEnergy_def]

theorem eLogEnergy_neg (f : E → ℝ) : eLogEnergy E (-f) = eLogEnergy E f := by
  rw [eLogEnergy_def, eLogEnergy_def]
  congr 1; ext p; simp only [Pi.neg_apply]; ring_nf

theorem eLogEnergy_smul (c : ℝ) (f : E → ℝ) :
    eLogEnergy E (c • f) = ENNReal.ofReal (c ^ 2) * eLogEnergy E f := by
  rw [eLogEnergy_def, eLogEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext p
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]
  congr 1; ring

theorem eLogEnergy_add_le {f g : E → ℝ} (hf : AEMeasurable f volume)
    (hg : AEMeasurable g volume) :
    eLogEnergy E (f + g) ≤ 2 * eLogEnergy E f + 2 * eLogEnergy E g := by
  let ν : Measure (E × E) := (volume : Measure E).prod (volume : Measure E)
  have hp : (volume : Measure (E × E)) = ν := Measure.volume_eq_prod E E
  have hmf : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal
      ((f p.1 - f p.2) ^ 2 * logNearKernel E (p.1 - p.2))) ν := by
    have h1 := hf.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    have h2 := hf.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (((h1.sub h2).pow_const 2).mul
        (measurable_logNearKernel.aemeasurable.comp_measurable measurable_sub))
  have hmg : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal
      ((g p.1 - g p.2) ^ 2 * logNearKernel E (p.1 - p.2))) ν := by
    have h1 := hg.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    have h2 := hg.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (((h1.sub h2).pow_const 2).mul
        (measurable_logNearKernel.aemeasurable.comp_measurable measurable_sub))
  rw [eLogEnergy_def, eLogEnergy_def, eLogEnergy_def, hp]
  calc ∫⁻ p : E × E, ENNReal.ofReal (((f + g) p.1 - (f + g) p.2) ^ 2 * logNearKernel E (p.1 - p.2))
        ∂ν
      ≤ ∫⁻ p : E × E, (2 * ENNReal.ofReal ((f p.1 - f p.2) ^ 2 * logNearKernel E (p.1 - p.2)) +
          2 * ENNReal.ofReal ((g p.1 - g p.2) ^ 2 * logNearKernel E (p.1 - p.2))) ∂ν := by
        refine lintegral_mono fun p ↦ ?_
        have hk := logNearKernel_nonneg (p.1 - p.2)
        have hsq : ((f p.1 + g p.1) - (f p.2 + g p.2)) ^ 2 ≤
            2 * (f p.1 - f p.2) ^ 2 + 2 * (g p.1 - g p.2) ^ 2 := by
          nlinarith [sq_nonneg ((f p.1 - f p.2) - (g p.1 - g p.2))]
        have hmul := mul_le_mul_of_nonneg_right hsq hk
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa [Pi.add_apply, add_mul, mul_assoc] using hmul
    _ = 2 * (∫⁻ p : E × E, ENNReal.ofReal ((f p.1 - f p.2) ^ 2 * logNearKernel E (p.1 - p.2)) ∂ν) +
          2 * ∫⁻ p : E × E, ENNReal.ofReal ((g p.1 - g p.2) ^ 2 * logNearKernel E (p.1 - p.2))
            ∂ν := by
        rw [lintegral_add_left' (hmf.const_mul 2), lintegral_const_mul'' 2 hmf,
          lintegral_const_mul'' 2 hmg]

/-- Translation-difference Fubini representation of `eLogEnergy`:
$$\iint_{E \times E} (f(x) - f(y))^2 k(x - y)\,dx\,dy
  = \int_E k(z) \left(\int_E (f(x) - f(x - z))^2\,dx\right) dz.$$ -/
theorem eLogEnergy_eq_lintegral_shift {f : E → ℝ} (hf : AEMeasurable f volume) :
    eLogEnergy E f =
      ∫⁻ z : E, ENNReal.ofReal (logNearKernel E z) *
        ∫⁻ x : E, ENNReal.ofReal ((f x - f (x - z)) ^ 2) := by
  let μ : Measure E := volume
  have hm_prod : AEMeasurable (fun p : E × E ↦
      ENNReal.ofReal ((f p.1 - f p.2) ^ 2 * logNearKernel E (p.1 - p.2))) (μ.prod μ) := by
    have h1 := hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))
    have h2 := hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (((h1.sub h2).pow_const 2).mul
        (measurable_logNearKernel.aemeasurable.comp_measurable measurable_sub))
  rw [eLogEnergy_def, Measure.volume_eq_prod E E, lintegral_prod_symm _ hm_prod]
  have hshift : ∀ y : E,
      ∫⁻ x : E, ENNReal.ofReal ((f x - f y) ^ 2 * logNearKernel E (x - y)) ∂μ =
        ∫⁻ z : E, ENNReal.ofReal ((f (z + y) - f y) ^ 2 * logNearKernel E z) ∂μ := fun y ↦ by
    have h := lintegral_add_right_eq_self (μ := μ)
      (fun z : E ↦ ENNReal.ofReal ((f z - f y) ^ 2 * logNearKernel E (z - y))) y
    simpa [add_sub_cancel_right] using h.symm
  simp_rw [hshift]
  have hm_inner : AEMeasurable (fun p : E × E ↦
      ENNReal.ofReal ((f (p.2 + p.1) - f p.1) ^ 2 * logNearKernel E p.2))
      (μ.prod μ) := by
    have hadd : QuasiMeasurePreserving (fun p : E × E ↦ p.2 + p.1) (μ.prod μ) μ :=
      MeasureTheory.quasiMeasurePreserving_add_swap (μ := μ) (ν := μ)
    have h1 := hf.comp_quasiMeasurePreserving hadd
    have h2 := hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (((h1.sub h2).pow_const 2).mul
        (measurable_logNearKernel.aemeasurable.comp_measurable measurable_snd))
  rw [lintegral_lintegral_swap hm_inner]
  refine lintegral_congr fun z ↦ ?_
  have hy : ∫⁻ y : E, ENNReal.ofReal ((f (z + y) - f y) ^ 2 * logNearKernel E z) ∂μ =
      ∫⁻ x : E, ENNReal.ofReal ((f x - f (x - z)) ^ 2 * logNearKernel E z) ∂μ := by
    have h := lintegral_add_right_eq_self (μ := μ)
      (fun x : E ↦ ENNReal.ofReal ((f x - f (x - z)) ^ 2 * logNearKernel E z)) z
    simpa [add_comm z, add_sub_cancel_right] using h
  rw [hy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (logNearKernel_nonneg z), mul_comm]

end EnergySpace

/-- Homogeneous logarithmic Dirichlet energy space $\mathbb{H}(\Omega)$ on a bounded subset
$\Omega \subseteq E$: functions $u \in L^2(E)$ vanishing a.e. outside $\Omega$ with finite
near-field singular integral `eLogEnergy E u < ⊤`. -/
@[ext]
structure LogDirichletSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Set E) (hΩ : Bornology.IsBounded Ω) where
  /-- Underlying `L²(E)` equivalence class. -/
  toLp : Lp ℝ 2 (volume : Measure E)
  /-- Homogeneous exterior Dirichlet condition $u = 0$ a.e. on $E \setminus \Omega$. -/
  ae_zero_outside : ∀ᵐ x ∂(volume : Measure E), x ∉ Ω → (toLp : E → ℝ) x = 0
  /-- Finiteness of the near-field singular double integral. -/
  eLogEnergy_lt_top : eLogEnergy E (toLp : E → ℝ) < ⊤

namespace LogDirichletSpace

section Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

/-- Coercion to a pointwise representative `E → ℝ` via `u.toLp`. -/
instance instCoeFun : CoeFun (LogDirichletSpace E Ω hΩ) (fun _ ↦ E → ℝ) where
  coe u := u.toLp

theorem coe_apply (u : LogDirichletSpace E Ω hΩ) (x : E) : u x = (u.toLp : E → ℝ) x := rfl

theorem aemeasurable_coe (u : LogDirichletSpace E Ω hΩ) :
    AEMeasurable (u : E → ℝ) (volume : Measure E) :=
  (Lp.aestronglyMeasurable u.toLp).aemeasurable

theorem toLp_injective :
    Function.Injective (toLp : LogDirichletSpace E Ω hΩ → Lp ℝ 2 (volume : Measure E)) :=
  fun _ _ h ↦ LogDirichletSpace.ext h

/-- Zero element of `LogDirichletSpace`. -/
instance instZero : Zero (LogDirichletSpace E Ω hΩ) where
  zero :=
    { toLp := 0
      ae_zero_outside := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx _
        exact hx
      eLogEnergy_lt_top := by
        rw [eLogEnergy_congr_ae (Lp.coeFn_zero ℝ 2 (volume : Measure E)), eLogEnergy_zero]
        exact ENNReal.zero_lt_top }

/-- Addition on `LogDirichletSpace`. -/
instance instAdd : Add (LogDirichletSpace E Ω hΩ) where
  add u v :=
    { toLp := u.toLp + v.toLp
      ae_zero_outside := by
        filter_upwards [Lp.coeFn_add u.toLp v.toLp, u.ae_zero_outside, v.ae_zero_outside]
          with x hadd hu hv hx
        rw [hadd, Pi.add_apply, hu hx, hv hx, add_zero]
      eLogEnergy_lt_top := by
        rw [eLogEnergy_congr_ae (Lp.coeFn_add u.toLp v.toLp)]
        exact (eLogEnergy_add_le (aemeasurable_coe u) (aemeasurable_coe v)).trans_lt
          (ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top (by norm_num) u.eLogEnergy_lt_top,
             ENNReal.mul_lt_top (by norm_num) v.eLogEnergy_lt_top⟩) }

/-- Negation on `LogDirichletSpace`. -/
instance instNeg : Neg (LogDirichletSpace E Ω hΩ) where
  neg u :=
    { toLp := -u.toLp
      ae_zero_outside := by
        filter_upwards [Lp.coeFn_neg u.toLp, u.ae_zero_outside] with x hneg hu hx
        rw [hneg, Pi.neg_apply, hu hx, neg_zero]
      eLogEnergy_lt_top := by
        rw [eLogEnergy_congr_ae (Lp.coeFn_neg u.toLp), eLogEnergy_neg]
        exact u.eLogEnergy_lt_top }

/-- Subtraction on `LogDirichletSpace`. -/
instance instSub : Sub (LogDirichletSpace E Ω hΩ) where
  sub u v :=
    { toLp := u.toLp - v.toLp
      ae_zero_outside := by
        filter_upwards [Lp.coeFn_sub u.toLp v.toLp, u.ae_zero_outside, v.ae_zero_outside]
          with x hsub hu hv hx
        rw [hsub, Pi.sub_apply, hu hx, hv hx, sub_zero]
      eLogEnergy_lt_top := by
        have hsub_eq : u.toLp - v.toLp = u.toLp + (-v.toLp) := sub_eq_add_neg _ _
        rw [hsub_eq, eLogEnergy_congr_ae (Lp.coeFn_add u.toLp (-v.toLp))]
        refine (eLogEnergy_add_le (aemeasurable_coe u)
          (Lp.aestronglyMeasurable (-v.toLp)).aemeasurable).trans_lt ?_
        rw [eLogEnergy_congr_ae (Lp.coeFn_neg v.toLp), eLogEnergy_neg]
        exact ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top (by norm_num) u.eLogEnergy_lt_top,
           ENNReal.mul_lt_top (by norm_num) v.eLogEnergy_lt_top⟩ }

/-- Real scalar multiplication on `LogDirichletSpace`. -/
instance instSMulReal : SMul ℝ (LogDirichletSpace E Ω hΩ) where
  smul c u :=
    { toLp := c • u.toLp
      ae_zero_outside := by
        filter_upwards [Lp.coeFn_smul c u.toLp, u.ae_zero_outside] with x hsm hu hx
        rw [hsm, Pi.smul_apply, hu hx, smul_zero]
      eLogEnergy_lt_top := by
        rw [eLogEnergy_congr_ae (Lp.coeFn_smul c u.toLp), eLogEnergy_smul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.eLogEnergy_lt_top }

/-- Natural scalar multiplication on `LogDirichletSpace`. -/
instance instSMulNat : SMul ℕ (LogDirichletSpace E Ω hΩ) where
  smul n u :=
    { toLp := n • u.toLp
      ae_zero_outside := by
        have hsm := Lp.coeFn_smul (n : ℝ) u.toLp
        rw [Nat.cast_smul_eq_nsmul ℝ] at hsm
        filter_upwards [hsm, u.ae_zero_outside] with x hx hu hnot
        rw [hx, Pi.smul_apply, hu hnot, smul_zero]
      eLogEnergy_lt_top := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, eLogEnergy_congr_ae (Lp.coeFn_smul (n : ℝ) u.toLp),
          eLogEnergy_smul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.eLogEnergy_lt_top }

/-- Integer scalar multiplication on `LogDirichletSpace`. -/
instance instSMulInt : SMul ℤ (LogDirichletSpace E Ω hΩ) where
  smul n u :=
    { toLp := n • u.toLp
      ae_zero_outside := by
        have hsm := Lp.coeFn_smul (n : ℝ) u.toLp
        rw [Int.cast_smul_eq_zsmul ℝ] at hsm
        filter_upwards [hsm, u.ae_zero_outside] with x hx hu hnot
        rw [hx, Pi.smul_apply, hu hnot, smul_zero]
      eLogEnergy_lt_top := by
        rw [← Int.cast_smul_eq_zsmul ℝ, eLogEnergy_congr_ae (Lp.coeFn_smul (n : ℝ) u.toLp),
          eLogEnergy_smul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.eLogEnergy_lt_top }

@[simp] theorem toLp_zero : (0 : LogDirichletSpace E Ω hΩ).toLp = 0 := rfl

@[simp] theorem toLp_add (u v : LogDirichletSpace E Ω hΩ) :
    (u + v).toLp = u.toLp + v.toLp := rfl

@[simp] theorem toLp_neg (u : LogDirichletSpace E Ω hΩ) : (-u).toLp = -u.toLp := rfl

@[simp] theorem toLp_sub (u v : LogDirichletSpace E Ω hΩ) :
    (u - v).toLp = u.toLp - v.toLp := rfl

@[simp] theorem toLp_smul (c : ℝ) (u : LogDirichletSpace E Ω hΩ) :
    (c • u).toLp = c • u.toLp := rfl

/-- Additive commutative group structure on `LogDirichletSpace`. -/
instance instAddCommGroup : AddCommGroup (LogDirichletSpace E Ω hΩ) :=
  fast_instance% toLp_injective.addCommGroup _ toLp_zero toLp_add toLp_neg toLp_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `LogDirichletSpace`. -/
instance instModuleReal : Module ℝ (LogDirichletSpace E Ω hΩ) :=
  fast_instance% toLp_injective.module ℝ
    { toFun := toLp, map_zero' := toLp_zero, map_add' := toLp_add } toLp_smul

/-- Integrability of `(u x - u y) * (v x - v y) * k(x - y)` on `E × E` for
`u, v : LogDirichletSpace`. -/
theorem integrable_nearField_diff_mul (u v : LogDirichletSpace E Ω hΩ) :
    Integrable (fun p : E × E ↦
      (u p.1 - u p.2) * (v p.1 - v p.2) * logNearKernel E (p.1 - p.2)) volume := by
  let ν : Measure (E × E) := (volume : Measure E).prod (volume : Measure E)
  have hp : (volume : Measure (E × E)) = ν := Measure.volume_eq_prod E E
  have hmeas : AEStronglyMeasurable (fun p : E × E ↦
      (u p.1 - u p.2) * (v p.1 - v p.2) * logNearKernel E (p.1 - p.2)) volume := by
    rw [hp]
    have hu1 := (aemeasurable_coe u).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    have hu2 := (aemeasurable_coe u).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    have hv1 := (aemeasurable_coe v).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    have hv2 := (aemeasurable_coe v).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    exact (((hu1.sub hu2).mul (hv1.sub hv2)).mul
      (measurable_logNearKernel.aemeasurable.comp_measurable measurable_sub)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc ∫⁻ p : E × E, ENNReal.ofReal
        ‖(u p.1 - u p.2) * (v p.1 - v p.2) * logNearKernel E (p.1 - p.2)‖
      ≤ ∫⁻ p : E × E, (ENNReal.ofReal ((u p.1 - u p.2) ^ 2 * logNearKernel E (p.1 - p.2)) +
          ENNReal.ofReal ((v p.1 - v p.2) ^ 2 * logNearKernel E (p.1 - p.2))) := by
        refine lintegral_mono fun p ↦ ?_
        have hk := logNearKernel_nonneg (p.1 - p.2)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hab : |(u p.1 - u p.2) * (v p.1 - v p.2)| ≤
            (u p.1 - u p.2) ^ 2 + (v p.1 - v p.2) ^ 2 := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|u p.1 - u p.2| - |v p.1 - v p.2|),
            sq_abs (u p.1 - u p.2), sq_abs (v p.1 - v p.2)]
        simpa [add_mul] using mul_le_mul_of_nonneg_right hab hk
    _ = eLogEnergy E u + eLogEnergy E v := by
        have hmu : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal
            ((u p.1 - u p.2) ^ 2 * logNearKernel E (p.1 - p.2))) ν := by
          have h1 := (aemeasurable_coe u).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_fst
              (μ := (volume : Measure E)) (ν := (volume : Measure E)))
          have h2 := (aemeasurable_coe u).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_snd
              (μ := (volume : Measure E)) (ν := (volume : Measure E)))
          exact ENNReal.measurable_ofReal.comp_aemeasurable
            (((h1.sub h2).pow_const 2).mul
              (measurable_logNearKernel.aemeasurable.comp_measurable measurable_sub))
        rw [eLogEnergy_def, eLogEnergy_def, hp, lintegral_add_left' hmu]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨u.eLogEnergy_lt_top, v.eLogEnergy_lt_top⟩

/-- Homogeneous near-field bilinear form
$$\mathcal{E}(u, v) = \frac{c_d}{2} \iint_{E \times E}
  (u(x) - u(y))(v(x) - v(y)) k(x - y)\,dx\,dy.$$ -/
def nearBilinearForm (u v : LogDirichletSpace E Ω hΩ) : ℝ :=
  (logLaplacianConst (Module.finrank ℝ E) / 2) *
    ∫ p : E × E, (u p.1 - u p.2) * (v p.1 - v p.2) * logNearKernel E (p.1 - p.2)

theorem nearBilinearForm_def (u v : LogDirichletSpace E Ω hΩ) :
    nearBilinearForm u v =
      (logLaplacianConst (Module.finrank ℝ E) / 2) *
        ∫ p : E × E, (u p.1 - u p.2) * (v p.1 - v p.2) * logNearKernel E (p.1 - p.2) := by
  rw [nearBilinearForm]

theorem nearBilinearForm_symm (u v : LogDirichletSpace E Ω hΩ) :
    nearBilinearForm u v = nearBilinearForm v u := by
  rw [nearBilinearForm_def, nearBilinearForm_def]
  congr 1; refine integral_congr_ae (.of_forall fun p ↦ by ring)

theorem nearBilinearForm_self_eq_toReal (u : LogDirichletSpace E Ω hΩ) :
    nearBilinearForm u u =
      (logLaplacianConst (Module.finrank ℝ E) / 2) * (eLogEnergy E u).toReal := by
  have hint : Integrable (fun p : E × E ↦ (u p.1 - u p.2) ^ 2 * logNearKernel E (p.1 - p.2))
      volume :=
    (integrable_nearField_diff_mul u u).congr (.of_forall fun p ↦ by dsimp; ring)
  have hnn : 0 ≤ᵐ[volume] fun p : E × E ↦ (u p.1 - u p.2) ^ 2 * logNearKernel E (p.1 - p.2) :=
    .of_forall fun p ↦ mul_nonneg (sq_nonneg _) (logNearKernel_nonneg _)
  rw [nearBilinearForm_def, eLogEnergy_def, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ by ring)

/-- **Bounded-domain Poincaré inequality for $\mathbb{H}(\Omega)$**: for `[Nontrivial E]` and
bounded `Ω ⊆ E`, there exists `C > 0` such that `‖u.toLp‖ ^ 2 ≤ C * nearBilinearForm u u` for all
`u : LogDirichletSpace E Ω hΩ`. -/
theorem exists_norm_toLp_sq_le_nearBilinearForm [Nontrivial E] (hΩ : Bornology.IsBounded Ω) :
    ∃ C > 0, ∀ u : LogDirichletSpace E Ω hΩ, ‖u.toLp‖ ^ 2 ≤ C * nearBilinearForm u u := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_ball (0 : E)
  let R : ℝ := max R₀ 1
  have hR_pos : 1 ≤ R := le_max_right R₀ 1
  have hΩ_ball : Ω ⊆ ball (0 : E) R := hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (4 * R)
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E (c := (3 / 4 : ℝ)) (by norm_num)
  let U : Set E := ball e₀ (1 / 4)
  have hU_vol : 0 < volume.real U :=
    ENNReal.toReal_pos (measure_ball_pos volume e₀ (by norm_num)).ne' measure_ball_lt_top.ne
  have hcd_pos : 0 < logLaplacianConst (Module.finrank ℝ E) :=
    logLaplacianConst_pos finrank_pos_of_nontrivial
  have hm_pos_real : (0 : ℝ) < m := by linarith
  refine ⟨2 * (m : ℝ) ^ 2 / (logLaplacianConst (Module.finrank ℝ E) * volume.real U),
    by positivity, fun u ↦ ?_⟩
  have hu_sq : ENNReal.ofReal (‖u.toLp‖ ^ 2) = ∫⁻ x : E, ENNReal.ofReal ((u x) ^ 2) := by
    have hint : Integrable (fun x : E ↦ (u x) ^ 2) volume := by
      simpa [sq] using L2.integrable_inner (𝕜 := ℝ) u.toLp u.toLp
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : (∫ x : E, ⟪(u.toLp : E → ℝ) x, (u.toLp : E → ℝ) x⟫_ℝ) = ∫ x : E, (u x) ^ 2 := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [coe_apply, sq]
    rw [heq, ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  have hU_point : ∀ h ∈ U,
      ENNReal.ofReal (‖u.toLp‖ ^ 2) ≤
        ENNReal.ofReal ((m : ℝ) ^ 2) * ENNReal.ofReal (logNearKernel E h) *
          ∫⁻ x : E, ENNReal.ofReal ((u x - u (x - h)) ^ 2) := by
    intro h hh
    rw [mem_ball, dist_eq_norm] at hh
    have hh_lt1 : ‖h‖ < 1 := by
      calc ‖h‖ = ‖(h - e₀) + e₀‖ := by abel_nf
        _ ≤ ‖h - e₀‖ + ‖e₀‖ := norm_add_le _ _
        _ < 1 / 4 + 3 / 4 := by linarith
        _ = 1 := by norm_num
    have hh_gt : 1 / 2 < ‖h‖ := by
      have : ‖e₀‖ ≤ ‖h - e₀‖ + ‖h‖ := by
        calc ‖e₀‖ = ‖(e₀ - h) + h‖ := by abel_nf
          _ ≤ ‖e₀ - h‖ + ‖h‖ := norm_add_le _ _
          _ = ‖h - e₀‖ + ‖h‖ := by rw [norm_sub_rev]
      linarith
    have hh_ne : h ≠ 0 := norm_pos_iff.mp (by positivity)
    have hk_ge : 1 ≤ logNearKernel E h := one_le_logNearKernel hh_ne hh_lt1
    have hdisj_ae : ∀ᵐ x ∂(volume : Measure E),
        (u x) ^ 2 ≤ (u x - u (x - (m : ℝ) • h)) ^ 2 := by
      have hshift_zero : ∀ᵐ x ∂(volume : Measure E),
          x - (m : ℝ) • h ∉ Ω → u (x - (m : ℝ) • h) = 0 :=
        (MeasureTheory.measurePreserving_sub_right (volume : Measure E)
          ((m : ℝ) • h)).quasiMeasurePreserving.ae u.ae_zero_outside
      filter_upwards [u.ae_zero_outside, hshift_zero] with x hx1 hx2
      by_cases hxΩ : x ∈ Ω
      · have hnot : x - (m : ℝ) • h ∉ Ω := by
          intro hmem
          have hxR : ‖x‖ < R := mem_ball_zero_iff.mp (hΩ_ball hxΩ)
          have hyR : ‖x - (m : ℝ) • h‖ < R := mem_ball_zero_iff.mp (hΩ_ball hmem)
          have hmh : 2 * R < ‖(m : ℝ) • h‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m)]
            nlinarith
          have htri : ‖(m : ℝ) • h‖ ≤ ‖x‖ + ‖x - (m : ℝ) • h‖ := by
            calc ‖(m : ℝ) • h‖ = ‖x - (x - (m : ℝ) • h)‖ := by abel_nf
              _ ≤ ‖x‖ + ‖x - (m : ℝ) • h‖ := norm_sub_le _ _
          linarith
        rw [hx2 hnot, sub_zero]
      · rw [hx1 hxΩ, zero_pow two_ne_zero]
        exact sq_nonneg _
    have htele : ∀ x : E,
        (u x - u (x - (m : ℝ) • h)) ^ 2 ≤
          (m : ℝ) * ∑ j ∈ Finset.range m,
            (u (x - (j : ℝ) • h) - u (x - ((j + 1 : ℕ) : ℝ) • h)) ^ 2 := by
      intro x
      have hsum : ∑ j ∈ Finset.range m,
          (u (x - (j : ℝ) • h) - u (x - ((j + 1 : ℕ) : ℝ) • h)) =
          u x - u (x - (m : ℝ) • h) := by
        have := Finset.sum_range_sub' (fun j : ℕ ↦ u (x - (j : ℝ) • h)) m
        simpa using this
      rw [← hsum]
      simpa using sq_sum_le_card_mul_sum_sq (Finset.range m)
        (fun j : ℕ ↦ u (x - (j : ℝ) • h) - u (x - ((j + 1 : ℕ) : ℝ) • h))
    have hstep_int : ∀ j : ℕ,
        ∫⁻ x : E, ENNReal.ofReal ((u (x - (j : ℝ) • h) - u (x - ((j + 1 : ℕ) : ℝ) • h)) ^ 2) =
          ∫⁻ x : E, ENNReal.ofReal ((u x - u (x - h)) ^ 2) := by
      intro j
      have hsub_eq : ∀ x : E, x - ((j + 1 : ℕ) : ℝ) • h = (x - (j : ℝ) • h) - h := fun x ↦ by
        push_cast; rw [add_smul, one_smul, sub_sub]
      simp_rw [hsub_eq]
      exact lintegral_sub_right_eq_self
        (fun y : E ↦ ENNReal.ofReal ((u y - u (y - h)) ^ 2)) ((j : ℝ) • h)
    have hbound1 : ENNReal.ofReal (‖u.toLp‖ ^ 2) ≤
        ENNReal.ofReal ((m : ℝ) ^ 2) *
          ∫⁻ x : E, ENNReal.ofReal ((u x - u (x - h)) ^ 2) := by
      rw [hu_sq]
      calc ∫⁻ x : E, ENNReal.ofReal ((u x) ^ 2)
          ≤ ∫⁻ x : E, ENNReal.ofReal ((u x - u (x - (m : ℝ) • h)) ^ 2) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hdisj_ae] with x hx
            exact ENNReal.ofReal_le_ofReal hx
        _ ≤ ∫⁻ x : E, ENNReal.ofReal ((m : ℝ) * ∑ j ∈ Finset.range m,
              (u (x - (j : ℝ) • h) - u (x - ((j + 1 : ℕ) : ℝ) • h)) ^ 2) :=
            lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (htele x)
        _ = ENNReal.ofReal (m : ℝ) * ∑ j ∈ Finset.range m,
              ∫⁻ x : E, ENNReal.ofReal
                ((u (x - (j : ℝ) • h) - u (x - ((j + 1 : ℕ) : ℝ) • h)) ^ 2) := by
            have hm_meas : ∀ j : ℕ, AEMeasurable (fun x : E ↦ ENNReal.ofReal
                ((u (x - (j : ℝ) • h) - u (x - ((j + 1 : ℕ) : ℝ) • h)) ^ 2)) volume := fun j ↦ by
              have h1 := (aemeasurable_coe u).comp_quasiMeasurePreserving
                (MeasureTheory.measurePreserving_sub_right (volume : Measure E)
                  ((j : ℝ) • h)).quasiMeasurePreserving
              have h2 := (aemeasurable_coe u).comp_quasiMeasurePreserving
                (MeasureTheory.measurePreserving_sub_right (volume : Measure E)
                  (((j + 1 : ℕ) : ℝ) • h)).quasiMeasurePreserving
              exact ENNReal.measurable_ofReal.comp_aemeasurable ((h1.sub h2).pow_const 2)
            have hrw : (fun x : E ↦ ENNReal.ofReal ((m : ℝ) * ∑ j ∈ Finset.range m,
                (u (x - (j : ℝ) • h) - u (x - ((j + 1 : ℕ) : ℝ) • h)) ^ 2)) =
                fun x : E ↦ ENNReal.ofReal (m : ℝ) * ∑ j ∈ Finset.range m,
                  ENNReal.ofReal
                    ((u (x - (j : ℝ) • h) - u (x - ((j + 1 : ℕ) : ℝ) • h)) ^ 2) := by
              ext x
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg m),
                ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
            rw [hrw, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_finset_sum_ae volume (Finset.range m) fun j _ ↦ hm_meas j]
        _ = ENNReal.ofReal ((m : ℝ) ^ 2) *
              ∫⁻ x : E, ENNReal.ofReal ((u x - u (x - h)) ^ 2) := by
            simp_rw [hstep_int, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [← mul_assoc, sq, ENNReal.ofReal_mul (Nat.cast_nonneg m),
              ENNReal.ofReal_natCast]
    calc ENNReal.ofReal (‖u.toLp‖ ^ 2)
        ≤ ENNReal.ofReal ((m : ℝ) ^ 2) * 1 *
            ∫⁻ x : E, ENNReal.ofReal ((u x - u (x - h)) ^ 2) := by
          simpa using hbound1
      _ ≤ ENNReal.ofReal ((m : ℝ) ^ 2) * ENNReal.ofReal (logNearKernel E h) *
            ∫⁻ x : E, ENNReal.ofReal ((u x - u (x - h)) ^ 2) := by
          gcongr
          simpa using ENNReal.ofReal_le_ofReal hk_ge
  have hint_U : ENNReal.ofReal (‖u.toLp‖ ^ 2) * volume U ≤
      ENNReal.ofReal ((m : ℝ) ^ 2) * eLogEnergy E u := by
    calc ENNReal.ofReal (‖u.toLp‖ ^ 2) * volume U
        = ∫⁻ _ in U, ENNReal.ofReal (‖u.toLp‖ ^ 2) := (setLIntegral_const U _).symm
      _ ≤ ∫⁻ h in U, ENNReal.ofReal ((m : ℝ) ^ 2) *
            (ENNReal.ofReal (logNearKernel E h) *
              ∫⁻ x : E, ENNReal.ofReal ((u x - u (x - h)) ^ 2)) :=
          setLIntegral_mono' isOpen_ball.measurableSet fun h hh ↦ by
            simpa [mul_assoc] using hU_point h hh
      _ ≤ ∫⁻ h : E, ENNReal.ofReal ((m : ℝ) ^ 2) *
            (ENNReal.ofReal (logNearKernel E h) *
              ∫⁻ x : E, ENNReal.ofReal ((u x - u (x - h)) ^ 2)) :=
          setLIntegral_le_lintegral U _
      _ = ENNReal.ofReal ((m : ℝ) ^ 2) * eLogEnergy E u := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            eLogEnergy_eq_lintegral_shift (aemeasurable_coe u)]
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.eLogEnergy_lt_top.ne) hint_U
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← measureReal_def,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hreal
  rw [nearBilinearForm_self_eq_toReal]
  have h1 : ‖u.toLp‖ ^ 2 ≤ (m : ℝ) ^ 2 * (eLogEnergy E u).toReal / volume.real U :=
    (le_div_iff₀ hU_vol).mpr hreal
  refine h1.trans_eq ?_
  field_simp [hU_vol.ne', hcd_pos.ne']

/-- Real inner product core on `LogDirichletSpace E Ω hΩ` induced by `nearBilinearForm`. -/
abbrev innerCore [Nontrivial E] (hΩ : Bornology.IsBounded Ω) :
    InnerProductSpace.Core ℝ (LogDirichletSpace E Ω hΩ) where
  inner := nearBilinearForm
  conj_inner_symm u v := by simp only [conj_trivial, nearBilinearForm_symm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real, nearBilinearForm_self_eq_toReal]
    have hcd := logLaplacianConst_pos finrank_pos_of_nontrivial (n := Module.finrank ℝ E)
    positivity
  definite u hu := by
    obtain ⟨C, _, hC⟩ := exists_norm_toLp_sq_le_nearBilinearForm (E := E) hΩ
    have h0 : ‖u.toLp‖ ^ 2 ≤ 0 := by simpa [hu] using hC u
    have hnorm0 : ‖u.toLp‖ = 0 := sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
    exact toLp_injective (norm_eq_zero.mp hnorm0)
  add_left u v w := by
    rw [nearBilinearForm_def, nearBilinearForm_def, nearBilinearForm_def, ← mul_add,
      ← integral_add (integrable_nearField_diff_mul u w) (integrable_nearField_diff_mul v w)]
    congr 1
    refine integral_congr_ae ?_
    have h1 : (fun p : E × E ↦ (u + v) p.1) =ᵐ[volume] fun p : E × E ↦ u p.1 + v p.1 := by
      rw [Measure.volume_eq_prod E E]
      exact QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst
        (Lp.coeFn_add u.toLp v.toLp)
    have h2 : (fun p : E × E ↦ (u + v) p.2) =ᵐ[volume] fun p : E × E ↦ u p.2 + v p.2 := by
      rw [Measure.volume_eq_prod E E]
      exact QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd
        (Lp.coeFn_add u.toLp v.toLp)
    filter_upwards [h1, h2] with p hp1 hp2
    change ((u + v) p.1 - (u + v) p.2) * (w p.1 - w p.2) * logNearKernel E (p.1 - p.2) = _
    rw [hp1, hp2]; ring
  smul_left u v c := by
    rw [nearBilinearForm_def, nearBilinearForm_def]
    simp only [conj_trivial]
    have hint : (∫ p : E × E, ((c • u) p.1 - (c • u) p.2) * (v p.1 - v p.2) *
        logNearKernel E (p.1 - p.2)) =
        c * ∫ p : E × E, (u p.1 - u p.2) * (v p.1 - v p.2) * logNearKernel E (p.1 - p.2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      have h1 : (fun p : E × E ↦ (c • u) p.1) =ᵐ[volume] fun p : E × E ↦ c * u p.1 := by
        rw [Measure.volume_eq_prod E E]
        exact QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst
          (Lp.coeFn_smul c u.toLp)
      have h2 : (fun p : E × E ↦ (c • u) p.2) =ᵐ[volume] fun p : E × E ↦ c * u p.2 := by
        rw [Measure.volume_eq_prod E E]
        exact QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd
          (Lp.coeFn_smul c u.toLp)
      filter_upwards [h1, h2] with p hp1 hp2
      rw [hp1, hp2]; ring
    rw [hint]; ring

/-- Normed additive commutative group structure on `LogDirichletSpace`. -/
instance instNormedAddCommGroup [Nontrivial E] :
    NormedAddCommGroup (LogDirichletSpace E Ω hΩ) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore hΩ)

/-- Real inner product space structure on `LogDirichletSpace`. -/
instance instInnerProductSpace [Nontrivial E] :
    InnerProductSpace ℝ (LogDirichletSpace E Ω hΩ) :=
  fast_instance% InnerProductSpace.ofCore (innerCore hΩ).toCore

theorem inner_eq [Nontrivial E] (u v : LogDirichletSpace E Ω hΩ) :
    ⟪u, v⟫_ℝ = nearBilinearForm u v := rfl

theorem norm_sq_eq [Nontrivial E] (u : LogDirichletSpace E Ω hΩ) :
    ‖u‖ ^ 2 = nearBilinearForm u u := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]

end Core

/-- Continuous linear inclusion `toL2CLM : LogDirichletSpace E Ω hΩ →L[ℝ] Lp ℝ 2 volume`. -/
def toL2CLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (Ω : Set E) (hΩ : Bornology.IsBounded Ω) :
    LogDirichletSpace E Ω hΩ →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  let hpoinc := exists_norm_toLp_sq_le_nearBilinearForm (E := E) hΩ
  LinearMap.mkContinuous
    { toFun := toLp, map_add' := toLp_add, map_smul' := toLp_smul }
    (Real.sqrt hpoinc.choose) fun u ↦ by
      have hsq : ‖u.toLp‖ ^ 2 ≤ (Real.sqrt hpoinc.choose * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hpoinc.choose_spec.1.le, norm_sq_eq]
        exact hpoinc.choose_spec.2 u
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))

section Complete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

@[simp]
theorem toL2CLM_apply [Nontrivial E] (u : LogDirichletSpace E Ω hΩ) :
    toL2CLM E Ω hΩ u = u.toLp := by
  rw [toL2CLM]; rfl

theorem toL2CLM_injective [Nontrivial E] :
    Function.Injective (toL2CLM E Ω hΩ) :=
  fun _ _ h ↦ toLp_injective (by simpa only [toL2CLM_apply] using h)

/-- `LogDirichletSpace E Ω hΩ` is a complete real Hilbert space. -/
instance instCompleteSpace [Nontrivial E] : CompleteSpace (LogDirichletSpace E Ω hΩ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have huL2 : CauchySeq (fun n ↦ (u n).toLp) := by
    simpa [Function.comp_def] using (toL2CLM E Ω hΩ).uniformContinuous.comp_cauchySeq hu
  obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete huL2
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hw₀).exists_seq_tendsto_ae
  have hw₀_out : ∀ᵐ x ∂(volume : Measure E), x ∉ Ω → (w₀ : E → ℝ) x = 0 := by
    have hall : ∀ᵐ x ∂(volume : Measure E), ∀ k : ℕ, x ∉ Ω → u (φ k) x = 0 :=
      ae_all_iff.mpr fun k ↦ (u (φ k)).ae_zero_outside
    filter_upwards [hφ_ae, hall] with x hlim hall_x hxΩ
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hall_x k hxΩ).symm)
  have hcd_pos : 0 < logLaplacianConst (Module.finrank ℝ E) :=
    logLaplacianConst_pos finrank_pos_of_nontrivial
  have hcauchy_energy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      eLogEnergy E ((u m - u n : LogDirichletSpace E Ω hΩ) : E → ℝ) ≤ ENNReal.ofReal ε := by
    intro ε hε
    have hrad : 0 < Real.sqrt ((logLaplacianConst (Module.finrank ℝ E) / 2) * ε) :=
      Real.sqrt_pos.mpr (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu _ hrad
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : ‖u m - u n‖ < Real.sqrt ((logLaplacianConst (Module.finrank ℝ E) / 2) * ε) := by
      simpa [dist_eq_norm] using hN m hm n hn
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdist.le 2
    rw [Real.sq_sqrt (by positivity), norm_sq_eq, nearBilinearForm_self_eq_toReal] at hsq
    have htoReal : (eLogEnergy E (u m - u n : LogDirichletSpace E Ω hΩ)).toReal ≤ ε :=
      le_of_mul_le_mul_left hsq (by positivity)
    rw [← ENNReal.ofReal_toReal (u m - u n).eLogEnergy_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal htoReal
  have hfatou : ∀ m : ℕ, ∀ B : ℝ≥0∞,
      (∀ᶠ k in atTop, eLogEnergy E ((u m - u (φ k) : LogDirichletSpace E Ω hΩ) : E → ℝ) ≤ B) →
      eLogEnergy E (fun x ↦ u m x - (w₀ : E → ℝ) x) ≤ B := by
    intro m B hB
    let ν : Measure (E × E) := (volume : Measure E).prod (volume : Measure E)
    have hp : (volume : Measure (E × E)) = ν := Measure.volume_eq_prod E E
    have hae1 : ∀ᵐ p : E × E ∂ν, Tendsto (fun k ↦ (u (φ k) : E → ℝ) p.1) atTop
        (𝓝 ((w₀ : E → ℝ) p.1)) :=
      Measure.quasiMeasurePreserving_fst.ae hφ_ae
    have hae2 : ∀ᵐ p : E × E ∂ν, Tendsto (fun k ↦ (u (φ k) : E → ℝ) p.2) atTop
        (𝓝 ((w₀ : E → ℝ) p.2)) :=
      Measure.quasiMeasurePreserving_snd.ae hφ_ae
    have hsub_ae : ∀ k : ℕ,
        eLogEnergy E (fun x ↦ u m x - u (φ k) x) =
          eLogEnergy E ((u m - u (φ k) : LogDirichletSpace E Ω hΩ) : E → ℝ) := fun k ↦
      eLogEnergy_congr_ae (Lp.coeFn_sub (u m).toLp (u (φ k)).toLp).symm
    have hmeas_k : ∀ k : ℕ, AEMeasurable (fun p : E × E ↦ ENNReal.ofReal
        (((u m p.1 - u (φ k) p.1) - (u m p.2 - u (φ k) p.2)) ^ 2 *
          logNearKernel E (p.1 - p.2))) ν := fun k ↦ by
      have hm1 := (aemeasurable_coe (u m)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
      have hm2 := (aemeasurable_coe (u m)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
      have hk1 := (aemeasurable_coe (u (φ k))).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
      have hk2 := (aemeasurable_coe (u (φ k))).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        ((((hm1.sub hk1).sub (hm2.sub hk2)).pow_const 2).mul
          (measurable_logNearKernel.aemeasurable.comp_measurable measurable_sub))
    rw [eLogEnergy_def, hp]
    calc ∫⁻ p : E × E, ENNReal.ofReal
          (((u m p.1 - (w₀ : E → ℝ) p.1) - (u m p.2 - (w₀ : E → ℝ) p.2)) ^ 2 *
            logNearKernel E (p.1 - p.2)) ∂ν
        ≤ ∫⁻ p : E × E, liminf (fun k ↦ ENNReal.ofReal
            (((u m p.1 - u (φ k) p.1) - (u m p.2 - u (φ k) p.2)) ^ 2 *
              logNearKernel E (p.1 - p.2))) atTop ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae1, hae2] with p hp1 hp2
          have hcont : Tendsto (fun k ↦ ENNReal.ofReal
              (((u m p.1 - u (φ k) p.1) - (u m p.2 - u (φ k) p.2)) ^ 2 *
                logNearKernel E (p.1 - p.2))) atTop
              (𝓝 (ENNReal.ofReal
                (((u m p.1 - (w₀ : E → ℝ) p.1) - (u m p.2 - (w₀ : E → ℝ) p.2)) ^ 2 *
                  logNearKernel E (p.1 - p.2)))) := by
            refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
            exact (((tendsto_const_nhds.sub hp1).sub (tendsto_const_nhds.sub hp2)).pow 2).mul
              tendsto_const_nhds
          exact hcont.liminf_eq.ge
      _ ≤ liminf (fun k ↦ eLogEnergy E (fun x ↦ u m x - u (φ k) x)) atTop := by
          simpa [eLogEnergy_def, hp] using lintegral_liminf_le' hmeas_k
      _ ≤ B := by
          refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
          filter_upwards [hB] with k hk
          rwa [hsub_ae k]
  obtain ⟨N₀, hN₀⟩ := hcauchy_energy 1 one_pos
  have hw₀_energy : eLogEnergy E (w₀ : E → ℝ) < ⊤ := by
    have hdiff : eLogEnergy E (fun x ↦ u N₀ x - (w₀ : E → ℝ) x) ≤ ENNReal.ofReal 1 := by
      refine hfatou N₀ (ENNReal.ofReal 1) ?_
      filter_upwards [hφ_mono.tendsto_atTop.eventually_ge_atTop N₀] with k hk
      exact hN₀ N₀ le_rfl (φ k) hk
    have hsum_eq : (w₀ : E → ℝ) =
        (u N₀ : E → ℝ) + -(fun x ↦ u N₀ x - (w₀ : E → ℝ) x) := by
      ext x; simp [coe_apply]
    rw [hsum_eq]
    refine (eLogEnergy_add_le (aemeasurable_coe (u N₀))
      ((aemeasurable_coe (u N₀)).sub (Lp.aestronglyMeasurable w₀).aemeasurable).neg).trans_lt ?_
    rw [eLogEnergy_neg]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) (u N₀).eLogEnergy_lt_top,
       ENNReal.mul_lt_top (by norm_num) (hdiff.trans_lt ENNReal.ofReal_lt_top)⟩
  let u₀ : LogDirichletSpace E Ω hΩ :=
    { toLp := w₀, ae_zero_outside := hw₀_out, eLogEnergy_lt_top := hw₀_energy }
  refine ⟨u₀, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hε' : 0 < (ε ^ 2) / (logLaplacianConst (Module.finrank ℝ E)) := by positivity
  obtain ⟨N, hN⟩ := hcauchy_energy _ hε'
  refine ⟨N, fun m hm ↦ ?_⟩
  have hle : eLogEnergy E (u m - u₀ : LogDirichletSpace E Ω hΩ) ≤
      ENNReal.ofReal ((ε ^ 2) / logLaplacianConst (Module.finrank ℝ E)) := by
    have hcoe_sub : ((u m - u₀ : LogDirichletSpace E Ω hΩ) : E → ℝ) =ᵐ[volume]
        fun x ↦ u m x - (w₀ : E → ℝ) x := Lp.coeFn_sub (u m).toLp w₀
    rw [eLogEnergy_congr_ae hcoe_sub]
    refine hfatou m _ ?_
    filter_upwards [hφ_mono.tendsto_atTop.eventually_ge_atTop N] with k hk
    exact hN m hm (φ k) hk
  rw [dist_eq_norm]
  have hsq : ‖u m - u₀‖ ^ 2 ≤ (ε / Real.sqrt 2) ^ 2 := by
    rw [norm_sq_eq, nearBilinearForm_self_eq_toReal, div_pow, Real.sq_sqrt (by norm_num)]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal hε'.le] at htr
    calc (logLaplacianConst (Module.finrank ℝ E) / 2) *
          (eLogEnergy E (u m - u₀ : LogDirichletSpace E Ω hΩ)).toReal
        ≤ (logLaplacianConst (Module.finrank ℝ E) / 2) *
            (ε ^ 2 / logLaplacianConst (Module.finrank ℝ E)) :=
          mul_le_mul_of_nonneg_left htr (by positivity)
      _ = ε ^ 2 / 2 := by field_simp [hcd_pos.ne']
  have hle_norm : ‖u m - u₀‖ ≤ ε / Real.sqrt 2 :=
    le_of_sq_le_sq hsq (by positivity)
  have hrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact hle_norm.trans_lt (div_lt_self hε hrt2)

end Complete

end LogDirichletSpace

end PaperLib.PDE
