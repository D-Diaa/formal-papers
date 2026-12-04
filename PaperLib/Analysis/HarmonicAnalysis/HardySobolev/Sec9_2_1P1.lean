module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.WeightedSpace
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P1.ExpSchwartz
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P1.HardySobolevSpace
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P1.HalfPlaneHardy
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P1.PaleyWiener
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P1.ExactDiagram

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# $b$-Line Hardy–Sobolev Spaces and Paley–Wiener Theorem

Canonical entry module for the single-line ($I = \{b\}$) Hardy–Sobolev spaces on
$\mathbb{R}_{>0}$ and their Paley–Wiener theory, re-exporting all definitions and theorems across
six modular components together with concrete intended-domain non-vacuity and sharpness witnesses:

1. `WeightedSpace`: the canonical multiplicative Haar measure `MeasureTheory.mellinMeasure 0`
   ($dt/t$), the $b$-line
   Sobolev weight $w_{b, N}(t) = t^{2b} \sum_{k=0}^N (\log t)^{2k}$ and equivalent smooth weight
   $t^{2b}(1 + (\log t)^2)^N$, the Hilbert space $W_b^{2N, 2}(\mathbb{R}_{>0})$
   (`BLineSobolevSpace b N`), the individual seminorms $\|\cdot\|_{b, k}$ ($0 \le k \le N$), the
   unitary logarithmic isomorphism `bLineSobolevLogEquiv`, and the idempotent indicator projections
   $M_{\rho_{a,+}}, M_{[1/a, 1]}, M_{\rho_{1,+}}$ with the top-row split short exact sequence.
2. `ExpSchwartz`: the space $\mathcal{S}_E(\mathbb{R}_{>0})$ (`HasExponentialDecayPosReal`,
   `expSchwartzSubmodule`) and support subspaces
   $\mathcal{S}_E(\mathbb{R}_{>0}, (1/a, +\infty))$ (both pointwise and topological-support
   formulations), density of $\mathcal{S}_E(\mathbb{R}_{>0})$ in $W_b^{2N, 2}(\mathbb{R}_{>0})$,
   and the closure characterization
   $$\overline{\mathcal{S}_E(\mathbb{R}_{>0}, (1/a, +\infty))}
     = M_{\rho_{a,+}} W_b^{2N, 2}(\mathbb{R}_{>0}).$$
3. `HardySobolevSpace`: the canonical normalized vertical-line measure $dy/(2\pi)$
   (`MeasureTheory.mellinVerticalMeasure`), the
   $b$-line Hardy–Sobolev Hilbert space $\mathrm{HS}_b^{2N, 2}(\mathbb{C})$
   (`BLineHardySobolev b N`) with exact norm identity
   $\|\Phi\|^2 = \sum_{k=0}^N \frac{1}{2\pi} \int |\partial_s^k \Phi(b + iy)|^2\, dy$,
   the linear isometric Mellin isomorphism
   `bLineMellinEquiv : BLineSobolevSpace b N ≃ₗᵢ[ℂ] BLineHardySobolev b N` agreeing with the
   classical Mellin transform and all its complex derivatives on $\mathcal{S}_E(\mathbb{R}_{>0})$,
   and the closed subspace $\mathrm{HS}_b^{2N, 2}(\mathbb{C}, (1/a, +\infty))$
   (`bLineHardySobolevUpperSubmodule`).
4. `HalfPlaneHardy`: the holomorphic left and right half-plane Hardy–Sobolev spaces
   $H^{2N, 2}(\mathbb{C}_{< b})$ and $H^{2N, 2}(\mathbb{C}_{> b})$ built directly on
   `Complex.IsInHalfPlaneHardy` and `Complex.paleyWiener_converse`, the bounded-holomorphic Hardy
   criterion (`isInHalfPlaneHardy_of_bounded_of_integrable_sq_boundary`), the forward and converse
   Paley–Wiener characterization (`isInLeftHalfPlaneHardySobolev_ext`,
   `exists_leftHalfPlaneHardySobolev_of_isIn`), boundary-trace compatibility
   (`leftHalfPlaneHardySobolevExt_boundary_ae`), and the isometric isomorphism
   `mellinLeftHalfPlaneEquiv`
   (`bLineSobolevUpperSubmodule b N 1 ≃ₗᵢ[ℂ] LeftHalfPlaneHardySobolev b N`).
5. `PaleyWiener`: the $b$-line Paley–Wiener space $\mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$
   ($a > 1$), the two-sided sharp Cauchy–Schwarz growth bound (`norm_intervalMellinEntire_le`),
   the left half-plane shift theorem
   (`isInLeftHalfPlaneHardySobolev_cpow_mul_of_isInPaleyWienerBLine`), the forward and converse
   Paley–Wiener theorems on $[1/a, 1]$ (`isInPaleyWienerBLine_intervalMellinEntire`,
   `exists_intervalSubmodule_of_isInPaleyWienerBLine`, `mellinPaleyWienerEquiv`), and $b$-line
   boundary-trace compatibility (`coeFn_mellinPaleyWienerEquiv_derivLp`,
   `paleyWienerBLineEntire_boundary_ae`).
6. `ExactDiagram`: the commutative diagram with short exact rows (`paleyWienerBottomIncl`,
   `paleyWienerBottomProj`, `paleyWienerDiagram_comm_left`, `paleyWienerDiagram_comm_right`,
   `ker_paleyWienerBottomProj_eq_range_bottomIncl`, `isClosed_range_paleyWienerBottomIncl`,
   `paleyWienerBottomProj_surjective`, `isOpenMap_paleyWienerBottomProj`).

In addition, this entry module supplies explicit, non-degenerate intended-domain witnesses
confirming joint non-vacuity and sharpness of the Paley–Wiener weight:

* `HardySobolev.intervalWitness`: a nonzero element of
  $M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$
  for every $b \in \mathbb{R}$, $N \in \mathbb{N}$, and $a > 1$ (namely the indicator
  $\mathbf{1}_{[1/a, 1]}$), proved nonzero (`intervalWitness_ne_zero`), together with its explicit
  entire Mellin transform $\mathcal{M}(\mathbf{1}_{[1/a, 1]})(s) = (1 - a^{-s}) / s$
  (`intervalMellinEntire_intervalWitness`), proving membership in `IsInPaleyWienerBLine b N a`
  (`isInPaleyWienerBLine_intervalWitness`) and nontriviality of `PaleyWienerBLine b N a`
  (`paleyWienerBLine_nontrivial`);
* `HardySobolev.not_isInPaleyWienerBLine_const_one` and
  `HardySobolev.not_isInPaleyWienerBLine_sq_witness`: negative sharpness witnesses showing that
  the constant function $1$ and the weight-$a^2$ Mellin transform fail `IsInPaleyWienerBLine b N a`;
* `HardySobolev.leftHalfPlaneWitness`: a nonzero element of
  $M_{\rho_{1,+}} W_b^{2N, 2}(\mathbb{R}_{>0})$ for every $b \in \mathbb{R}$ and $N \in \mathbb{N}$
  (namely $\mathbf{1}_{[1, 2]}$), proving that `LeftHalfPlaneHardySobolev b N` and
  `BLineHardySobolev b N` are nontrivial for all $b, N$ (`leftHalfPlaneHardySobolev_nontrivial`).

## Main declarations

* `HardySobolev.BLineSobolevSpace`, `HardySobolev.bLineSobolevSeminorm`,
  `HardySobolev.norm_sq_eq_sum_bLineSobolevSeminormSq`, `HardySobolev.bLineSobolevLogEquiv`.
* `HardySobolev.HasExponentialDecayPosReal`, `HardySobolev.denseRange_expSchwartzToBLineSobolev`,
  `HardySobolev.closure_expSchwartzUpper_eq_upperSubmodule`,
  `HardySobolev.closure_expSchwartzTsupportUpper_eq_upperSubmodule`.
* `HardySobolev.BLineHardySobolev`, `HardySobolev.bLineMellinEquiv`,
  `HardySobolev.norm_derivLp_bLineMellinEquiv_sq`,
  `HardySobolev.coeFn_bLineMellinEquiv_expSchwartz`,
  `HardySobolev.closure_mellin_expSchwartzUpper_eq`.
* `HardySobolev.IsInLeftHalfPlaneHardySobolev`, `HardySobolev.LeftHalfPlaneHardySobolev`,
  `HardySobolev.mellinLeftHalfPlaneEquiv`, `HardySobolev.isInLeftHalfPlaneHardySobolev_ext`,
  `HardySobolev.exists_leftHalfPlaneHardySobolev_of_isIn`.
* `HardySobolev.IsInPaleyWienerBLine`, `HardySobolev.PaleyWienerBLine`,
  `HardySobolev.mellinPaleyWienerEquiv`, `HardySobolev.norm_intervalMellinEntire_le`,
  `HardySobolev.isInLeftHalfPlaneHardySobolev_cpow_mul_of_isInPaleyWienerBLine`,
  `HardySobolev.isInPaleyWienerBLine_intervalMellinEntire`,
  `HardySobolev.exists_intervalSubmodule_of_isInPaleyWienerBLine`.
* `HardySobolev.paleyWienerBottomIncl`, `HardySobolev.paleyWienerBottomProj`,
  `HardySobolev.paleyWienerDiagram_comm_left`, `HardySobolev.paleyWienerDiagram_comm_right`,
  `HardySobolev.ker_paleyWienerBottomProj_eq_range_bottomIncl`.
* `HardySobolev.intervalWitness`, `HardySobolev.intervalWitness_ne_zero`,
  `HardySobolev.intervalMellinEntire_intervalWitness`,
  `HardySobolev.isInPaleyWienerBLine_intervalWitness`,
  `HardySobolev.not_isInPaleyWienerBLine_const_one`,
  `HardySobolev.not_isInPaleyWienerBLine_sq_witness`,
  `HardySobolev.paleyWienerBLine_nontrivial`,
  `HardySobolev.leftHalfPlaneWitness`, `HardySobolev.leftHalfPlaneHardySobolev_nontrivial`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

open PaperLib.HardySobolev

namespace HardySobolev

/-! ### Concrete intended-domain non-vacuity witnesses -/

section Witnesses

/-- For any $b \in \mathbb{R}$, $N \in \mathbb{N}$, and $a > 1$, the indicator function
$\mathbf{1}_{[1/a, 1]}$ belongs to $W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
theorem memLp_indicator_Icc_bLineSobolev {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a) :
    MemLp (Set.indicator (Icc a⁻¹ 1) (fun _ : ℝ ↦ (1 : ℂ))) 2 (bLinePolyMeasure b N) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hmeas : AEStronglyMeasurable (Set.indicator (Icc a⁻¹ 1) (fun _ : ℝ ↦ (1 : ℂ)))
      (bLinePolyMeasure b N) :=
    aestronglyMeasurable_const.indicator measurableSet_Icc
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hfin : bLinePolyMeasure b N (Icc a⁻¹ 1) < ⊤ := by
    rw [bLinePolyMeasure_eq_withDensity_volume, withDensity_apply _ measurableSet_Icc]
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (2 * b - 1) * logPolyWeight N (Real.log t))
        (Icc a⁻¹ 1) := by
      have hpos : ∀ t ∈ Icc a⁻¹ 1, t ≠ 0 := fun t ht ↦ ((inv_pos.mpr ha0).trans_le ht.1).ne'
      exact (ContinuousOn.rpow_const continuousOn_id (fun t ht ↦ Or.inl (hpos t ht))).mul
        ((continuous_logPolyWeight N).comp_continuousOn (Real.continuousOn_log.mono
          (fun t ht ↦ hpos t ht)))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hle : (∫⁻ t in Icc a⁻¹ 1,
        ENNReal.ofReal (t ^ (2 * b - 1) * logPolyWeight N (Real.log t))
        ∂volume.restrict (Ioi (0 : ℝ))) ≤
        ∫⁻ _ in Icc a⁻¹ 1, ENNReal.ofReal (max C 0) ∂volume.restrict (Ioi (0 : ℝ)) := by
      refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
      exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC t ht)).trans
        (le_max_left C 0)
    refine lt_of_le_of_lt hle ?_
    rw [setLIntegral_const, Measure.restrict_apply measurableSet_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) isCompact_Icc.measure_lt_top)
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc a⁻¹ 1) (bLinePolyMeasure b N) :=
    integrableOn_const hfin.ne
  refine (hconst.integrable_indicator measurableSet_Icc).congr (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Icc a⁻¹ 1 <;> simp [ht]

/-- Concrete witness $u_{a} = \mathbf{1}_{[1/a, 1]} \in M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$
for any $b \in \mathbb{R}$, $N \in \mathbb{N}$, and $a > 1$. -/
def intervalWitness (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    bLineSobolevIntervalSubmodule b N a :=
  ⟨(memLp_indicator_Icc_bLineSobolev ha).toLp _, by
    rw [mem_bLineSobolevIntervalSubmodule_iff_ae_zero_compl]
    filter_upwards [(memLp_indicator_Icc_bLineSobolev ha).coeFn_toLp] with t ht hnot
    rw [ht, indicator_of_notMem hnot]⟩

/-- Explicit closed-form Mellin transform of `intervalWitness b N ha`:
$$\mathcal{M}(\mathbf{1}_{[1/a, 1]})(s) = \frac{1 - a^{-s}}{s} \qquad (s \ne 0).$$ -/
theorem intervalMellinEntire_intervalWitness {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    {s : ℂ} (hs : s ≠ 0) :
    intervalMellinEntire a (intervalWitness b N ha) s = (1 - (a : ℂ) ^ (-s)) / s := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  have hcoe : (fun ξ : ℝ ↦ ((intervalWitness b N ha).1 : ℝ → ℂ) (Real.exp ξ))
      =ᵐ[volume.restrict (Icc (-Real.log a) 0)] fun _ ↦ (1 : ℂ) := by
    have h0 : ∀ᵐ t ∂bLinePolyMeasure b N,
        (((memLp_indicator_Icc_bLineSobolev (b := b) (N := N) ha).toLp
          (Set.indicator (Icc a⁻¹ 1) (fun _ : ℝ ↦ (1 : ℂ))) : BLineSobolevSpace b N) : ℝ → ℂ) t =
          Set.indicator (Icc a⁻¹ 1) (fun _ : ℝ ↦ (1 : ℂ)) t :=
      (memLp_indicator_Icc_bLineSobolev (b := b) (N := N) ha).coeFn_toLp
    have h1 := (volume_ac_logPolyMeasure N).ae_le (ae_comp_exp_of_ae_bLineSobolev h0)
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Icc] with ξ hξ hmem
    change (((memLp_indicator_Icc_bLineSobolev (b := b) (N := N) ha).toLp _ :
        BLineSobolevSpace b N) : ℝ → ℂ) (Real.exp ξ) = 1
    rw [hξ, indicator_of_mem]
    refine ⟨?_, ?_⟩
    · have := Real.exp_le_exp.mpr hmem.1
      rwa [Real.exp_neg, Real.exp_log ha0] at this
    · have := Real.exp_le_exp.mpr hmem.2
      rwa [Real.exp_zero] at this
  have hcongr : ∫ ξ in Icc (-Real.log a) 0,
      ((intervalWitness b N ha).1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ)) =
      ∫ ξ in Icc (-Real.log a) 0, Complex.exp (s * (ξ : ℂ)) :=
    integral_congr_ae (hcoe.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; rw [hξ, one_mul])
  rw [intervalMellinEntire_def, hcongr, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ ξ ∈ Set.uIcc (-Real.log a) 0,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (s * (x : ℂ)) / s) (Complex.exp (s * (ξ : ℂ))) ξ :=
    fun ξ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ s * (x : ℂ)) s ξ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul s
      have h2 := (h1.cexp).div_const s
      simpa [mul_div_cancel_right₀ _ hs] using h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hpow : Complex.exp (s * ((-Real.log a : ℝ) : ℂ)) = (a : ℂ) ^ (-s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha0.ne'),
      ← Complex.ofReal_log ha0.le]
    congr 1; push_cast; ring
  rw [ofReal_zero, mul_zero, Complex.exp_zero, hpow, sub_div]

/-- `intervalWitness b N ha` is strictly nonzero for every $b \in \mathbb{R}$, $N \in \mathbb{N}$,
and $a > 1$. -/
theorem intervalWitness_ne_zero (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    intervalWitness b N ha ≠ 0 := by
  intro h0
  have heval := intervalMellinEntire_intervalWitness (b := b) (N := N) ha (s := (1 : ℂ)) one_ne_zero
  have hzero : intervalMellinEntire a (intervalWitness b N ha) 1 = 0 := by
    rw [h0, intervalMellinEntire_zero]
  rw [hzero, div_one, Complex.cpow_neg_one] at heval
  have ha1 : ((a : ℂ)⁻¹) = 1 := sub_eq_zero.mp heval.symm |>.symm
  have ha_eq : (a : ℂ) = 1 := by simpa using congrArg Inv.inv ha1
  exact ha.ne' (Complex.ofReal_injective ha_eq)

/-- Non-vacuity of $\mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$: for every $b \in \mathbb{R}$,
$N \in \mathbb{N}$, and $a > 1$, `PaleyWienerBLine b N a` is nontrivial. -/
theorem paleyWienerBLine_nontrivial (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    Nontrivial (PaleyWienerBLine b N a) :=
  ⟨⟨mellinPaleyWienerEquiv b N a (intervalWitness b N ha), 0, fun h ↦
    intervalWitness_ne_zero b N ha ((mellinPaleyWienerEquiv b N a).injective (by simpa using h))⟩⟩

/-- Concrete witness in $M_{\rho_{1,+}} W_b^{2N, 2}(\mathbb{R}_{>0})$: the indicator
$\mathbf{1}_{[1, 2]}$, supported on $[1, 2] \subset [1, \infty)$. -/
theorem memLp_indicator_Icc_one_two_bLineSobolev (b : ℝ) (N : ℕ) :
    MemLp (Set.indicator (Icc (1 : ℝ) 2) (fun _ : ℝ ↦ (1 : ℂ))) 2 (bLinePolyMeasure b N) := by
  have hmeas : AEStronglyMeasurable (Set.indicator (Icc (1 : ℝ) 2) (fun _ : ℝ ↦ (1 : ℂ)))
      (bLinePolyMeasure b N) :=
    aestronglyMeasurable_const.indicator measurableSet_Icc
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hfin : bLinePolyMeasure b N (Icc (1 : ℝ) 2) < ⊤ := by
    rw [bLinePolyMeasure_eq_withDensity_volume, withDensity_apply _ measurableSet_Icc]
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (2 * b - 1) * logPolyWeight N (Real.log t))
        (Icc (1 : ℝ) 2) := by
      have hpos : ∀ t ∈ Icc (1 : ℝ) 2, t ≠ 0 := fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
      exact (ContinuousOn.rpow_const continuousOn_id (fun t ht ↦ Or.inl (hpos t ht))).mul
        ((continuous_logPolyWeight N).comp_continuousOn (Real.continuousOn_log.mono
          (fun t ht ↦ hpos t ht)))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hle : (∫⁻ t in Icc (1 : ℝ) 2,
        ENNReal.ofReal (t ^ (2 * b - 1) * logPolyWeight N (Real.log t))
        ∂volume.restrict (Ioi (0 : ℝ))) ≤
        ∫⁻ _ in Icc (1 : ℝ) 2, ENNReal.ofReal (max C 0) ∂volume.restrict (Ioi (0 : ℝ)) := by
      refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
      exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC t ht)).trans
        (le_max_left C 0)
    refine lt_of_le_of_lt hle ?_
    rw [setLIntegral_const, Measure.restrict_apply measurableSet_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) isCompact_Icc.measure_lt_top)
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (1 : ℝ) 2) (bLinePolyMeasure b N) :=
    integrableOn_const hfin.ne
  refine (hconst.integrable_indicator measurableSet_Icc).congr (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Icc (1 : ℝ) 2 <;> simp [ht]

/-- Concrete witness $\mathbf{1}_{[1, 2]} \in M_{\rho_{1,+}} W_b^{2N, 2}(\mathbb{R}_{>0})$
for any $b \in \mathbb{R}$ and $N \in \mathbb{N}$. -/
def leftHalfPlaneWitness (b : ℝ) (N : ℕ) : bLineSobolevUpperSubmodule b N 1 :=
  ⟨(memLp_indicator_Icc_one_two_bLineSobolev b N).toLp _, by
    rw [mem_bLineSobolevUpperSubmodule_iff_ae_zero_compl]
    filter_upwards [(memLp_indicator_Icc_one_two_bLineSobolev b N).coeFn_toLp] with t ht hnot
    rw [ht, indicator_of_notMem]
    intro hmem
    exact hnot (by simpa using hmem.1)⟩

/-- `leftHalfPlaneWitness b N` is strictly nonzero for every $b \in \mathbb{R}$ and
$N \in \mathbb{N}$. -/
theorem leftHalfPlaneWitness_ne_zero (b : ℝ) (N : ℕ) :
    leftHalfPlaneWitness b N ≠ 0 := by
  intro h0
  have hval : (leftHalfPlaneWitness b N).1 = 0 := congrArg Subtype.val h0
  have hnorm : ‖(leftHalfPlaneWitness b N).1‖ ^ 2 = 0 := by
    rw [hval, norm_zero, zero_pow two_ne_zero]
  have hpos : 0 < ‖(leftHalfPlaneWitness b N).1‖ ^ 2 := by
    rw [← (bLineSobolevLogEquiv b N).norm_map, norm_sq_logPolyMeasure_eq_sum]
    have h0_le : ∫ ξ : ℝ,
          ‖(bLineSobolevLogEquiv b N (leftHalfPlaneWitness b N).1 : ℝ → ℂ) ξ *
            ((ξ : ℂ) ^ 0)‖ ^ 2 ≤
        ∑ k ∈ Finset.range (N + 1),
          ∫ ξ : ℝ, ‖(bLineSobolevLogEquiv b N (leftHalfPlaneWitness b N).1 : ℝ → ℂ) ξ *
            ((ξ : ℂ) ^ k)‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ ∫ ξ : ℝ,
          ‖(bLineSobolevLogEquiv b N (leftHalfPlaneWitness b N).1 : ℝ → ℂ) ξ *
            ((ξ : ℂ) ^ k)‖ ^ 2)
        (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.mem_range.mpr (Nat.succ_pos N))
    refine lt_of_lt_of_le ?_ h0_le
    have hcoe := (volume_ac_logPolyMeasure N).ae_eq
      (coeFn_bLineSobolevLogEquiv b N (leftHalfPlaneWitness b N).1)
    have h0 : ∀ᵐ t ∂bLinePolyMeasure b N,
        (((memLp_indicator_Icc_one_two_bLineSobolev b N).toLp
          (Set.indicator (Icc (1 : ℝ) 2) (fun _ : ℝ ↦ (1 : ℂ))) : BLineSobolevSpace b N) :
          ℝ → ℂ) t = Set.indicator (Icc (1 : ℝ) 2) (fun _ : ℝ ↦ (1 : ℂ)) t :=
      (memLp_indicator_Icc_one_two_bLineSobolev b N).coeFn_toLp
    have hcoe2 := (volume_ac_logPolyMeasure N).ae_le (ae_comp_exp_of_ae_bLineSobolev h0)
    have hae : (fun ξ : ℝ ↦
          ‖(bLineSobolevLogEquiv b N (leftHalfPlaneWitness b N).1 : ℝ → ℂ) ξ *
            ((ξ : ℂ) ^ 0)‖ ^ 2) =ᵐ[volume]
        Set.indicator (Icc 0 (Real.log 2)) (fun ξ : ℝ ↦ Real.exp (2 * b * ξ)) := by
      filter_upwards [hcoe, hcoe2] with ξ h1 h2
      dsimp only [leftHalfPlaneWitness] at h1 ⊢
      rw [h1, h2, pow_zero, mul_one]
      by_cases hmem : ξ ∈ Icc 0 (Real.log 2)
      · have hexp_mem : Real.exp ξ ∈ Icc (1 : ℝ) 2 := by
          refine ⟨?_, ?_⟩
          · simpa [Real.exp_zero] using Real.exp_le_exp.mpr hmem.1
          · simpa [Real.exp_log two_pos] using Real.exp_le_exp.mpr hmem.2
        rw [indicator_of_mem hexp_mem, indicator_of_mem hmem, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      · have hexp_not : Real.exp ξ ∉ Icc (1 : ℝ) 2 := by
          intro hexp_mem; apply hmem
          refine ⟨?_, ?_⟩
          · have := Real.log_le_log zero_lt_one hexp_mem.1
            rwa [Real.log_one, Real.log_exp] at this
          · have := Real.log_le_log (Real.exp_pos ξ) hexp_mem.2
            rwa [Real.log_exp] at this
        rw [indicator_of_notMem hexp_not, indicator_of_notMem hmem, mul_zero, norm_zero,
          zero_pow two_ne_zero]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Icc]
    have hmin_pos : 0 < Real.exp (min 0 (2 * b * Real.log 2)) := Real.exp_pos _
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hint1 : IntegrableOn (fun ξ : ℝ ↦ Real.exp (2 * b * ξ)) (Icc 0 (Real.log 2)) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
    have hint0 : IntegrableOn (fun _ : ℝ ↦ Real.exp (min 0 (2 * b * Real.log 2)))
        (Icc 0 (Real.log 2)) volume :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have hmono : ∫ _ in Icc 0 (Real.log 2), Real.exp (min 0 (2 * b * Real.log 2)) ≤
        ∫ ξ in Icc 0 (Real.log 2), Real.exp (2 * b * ξ) := by
      refine setIntegral_mono_on hint0 hint1 measurableSet_Icc fun ξ hξ ↦ Real.exp_le_exp.mpr ?_
      by_cases hb : 0 ≤ b
      · exact (min_le_left _ _).trans (by nlinarith [hξ.1])
      · exact (min_le_right _ _).trans (by nlinarith [hξ.2])
    have hconst_pos : 0 < ∫ _ in Icc 0 (Real.log 2), Real.exp (min 0 (2 * b * Real.log 2)) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hlog2_pos.le, smul_eq_mul]
      exact mul_pos hlog2_pos hmin_pos
    exact hconst_pos.trans_le hmono
  linarith

/-- Non-vacuity of $H^{2N, 2}(\mathbb{C}_{< b})$: for every $b \in \mathbb{R}$ and
$N \in \mathbb{N}$, `LeftHalfPlaneHardySobolev b N` is nontrivial. -/
theorem leftHalfPlaneHardySobolev_nontrivial (b : ℝ) (N : ℕ) :
    Nontrivial (LeftHalfPlaneHardySobolev b N) :=
  ⟨⟨mellinLeftHalfPlaneEquiv b N (leftHalfPlaneWitness b N), 0, fun h ↦
    leftHalfPlaneWitness_ne_zero b N ((mellinLeftHalfPlaneEquiv b N).injective (by simpa using h))⟩⟩

/-- Positive intended-domain witness: for every $b \in \mathbb{R}$, $N \in \mathbb{N}$, and
$a > 1$, the entire Mellin transform of `intervalWitness b N ha` satisfies
`IsInPaleyWienerBLine b N a`. -/
theorem isInPaleyWienerBLine_intervalWitness (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    IsInPaleyWienerBLine b N a (intervalMellinEntire a (intervalWitness b N ha)) :=
  isInPaleyWienerBLine_intervalMellinEntire ha (intervalWitness b N ha)

/-- Negative sharpness witness: the nonzero constant entire function $s \mapsto 1$ does not
belong to `IsInPaleyWienerBLine b N a` for any $b \in \mathbb{R}$, $N \in \mathbb{N}$, and
$a > 1$. -/
theorem not_isInPaleyWienerBLine_const_one (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    ¬ IsInPaleyWienerBLine b N a (fun _ : ℂ ↦ (1 : ℂ)) := by
  rintro ⟨_, _, C, hC⟩
  have ha0 : 0 < a := zero_lt_one.trans ha
  let M : ℝ := max C 0
  let x : ℝ := M ^ 2 + 1
  have hx : 0 < x := by positivity
  have hbd := hC (x : ℂ) (by simpa using hx.ne')
  simp only [norm_one, ofReal_re] at hbd
  have h1 : 1 ≤ M * Real.sqrt ((1 - a ^ (-2 * x)) / x) :=
    hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _))
  have hq_nonneg : 0 ≤ (1 - a ^ (-2 * x)) / x := by
    have : a ^ (-2 * x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha.le (by linarith)
    exact div_nonneg (by linarith) hx.le
  have hsq : 1 ≤ M ^ 2 * ((1 - a ^ (-2 * x)) / x) := by
    have hpow := pow_le_pow_left₀ zero_le_one h1 2
    rwa [one_pow, mul_pow, Real.sq_sqrt hq_nonneg] at hpow
  have hlt : (1 - a ^ (-2 * x)) / x < 1 / x :=
    div_lt_div_of_pos_right (by linarith [Real.rpow_pos_of_pos ha0 (-2 * x)]) hx
  have hlt2 : M ^ 2 * ((1 - a ^ (-2 * x)) / x) ≤ M ^ 2 * (1 / x) :=
    mul_le_mul_of_nonneg_left hlt.le (sq_nonneg M)
  have hlt3 : M ^ 2 * (1 / x) < 1 := by
    rw [mul_one_div, div_lt_one hx]
    dsimp only [x]; linarith
  linarith

/-- Sharpness of the Paley–Wiener weight parameter $a > 1$: the entire Mellin transform of
$\mathbf{1}_{[1/a^2, 1]}$ belongs to `IsInPaleyWienerBLine b N (a ^ 2)` (hence is entire and lies
in $H^{2N, 2}(\mathbb{C}_{> b})$), yet fails `IsInPaleyWienerBLine b N a`. -/
theorem not_isInPaleyWienerBLine_sq_witness (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    let ha2 : 1 < a ^ 2 := by nlinarith
    ¬ IsInPaleyWienerBLine b N a (intervalMellinEntire (a ^ 2) (intervalWitness b N ha2)) := by
  intro ha2
  rintro ⟨_, _, C, hC⟩
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog : 0 < Real.log a := Real.log_pos ha
  let M : ℝ := max C 0
  let x : ℝ := (M ^ 2 + 1) / (2 * (Real.log a) ^ 2)
  have hx : 0 < x := by positivity
  have hs_ne : ((-x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hx.ne')
  have hre_ne : ((-x : ℝ) : ℂ).re ≠ 0 := by simpa using hx.ne'
  have hbd := hC ((-x : ℝ) : ℂ) hre_ne
  rw [intervalMellinEntire_intervalWitness ha2 hs_ne] at hbd
  have hpow_eq : ((a ^ 2 : ℝ) : ℂ) ^ (-((-x : ℝ) : ℂ)) = ((a ^ (2 * x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, neg_neg, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ a ^ 2)]
    congr 1
    rw [Real.rpow_def_of_pos (by positivity : 0 < a ^ 2), Real.log_pow,
      Real.rpow_def_of_pos ha0]
    congr 1; push_cast; ring
  have hnum_pos : 0 < a ^ (2 * x) - 1 := by
    have : (1 : ℝ) < a ^ (2 * x) := Real.one_lt_rpow ha (by positivity)
    linarith
  have hq_pos : 0 < (a ^ (2 * x) - 1) / x := div_pos hnum_pos hx
  have hnorm_lhs : ‖(1 - ((a ^ 2 : ℝ) : ℂ) ^ (-((-x : ℝ) : ℂ))) / ((-x : ℝ) : ℂ)‖ =
      (a ^ (2 * x) - 1) / x := by
    rw [hpow_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs, show (1 - a ^ (2 * x)) / (-x) = (a ^ (2 * x) - 1) / x by
        rw [div_neg]; ring,
      abs_of_pos hq_pos]
  have hq_rhs : (1 - a ^ (-2 * ((-x : ℝ) : ℂ).re)) / ((-x : ℝ) : ℂ).re =
      (a ^ (2 * x) - 1) / x := by
    have hre_val : ((-x : ℝ) : ℂ).re = -x := by simp
    rw [hre_val, show (-2 : ℝ) * (-x) = 2 * x by ring, div_neg]
    ring
  rw [hnorm_lhs, hq_rhs] at hbd
  have hleM : (a ^ (2 * x) - 1) / x ≤ M * Real.sqrt ((a ^ (2 * x) - 1) / x) :=
    hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _))
  have hsqrt_le : Real.sqrt ((a ^ (2 * x) - 1) / x) ≤ M := by
    have hpos_s : 0 < Real.sqrt ((a ^ (2 * x) - 1) / x) := Real.sqrt_pos.mpr hq_pos
    have hmul : Real.sqrt ((a ^ (2 * x) - 1) / x) * Real.sqrt ((a ^ (2 * x) - 1) / x) ≤
        M * Real.sqrt ((a ^ (2 * x) - 1) / x) := by
      rwa [Real.mul_self_sqrt hq_pos.le]
    exact le_of_mul_le_mul_right hmul hpos_s
  have hq_le : (a ^ (2 * x) - 1) / x ≤ M ^ 2 := by
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt hq_pos.le] at hpow
  have hexp_lb : 1 + (2 * Real.log a * x) + (2 * Real.log a * x) ^ 2 / 2 ≤ a ^ (2 * x) := by
    have h3 := Real.sum_le_exp_of_nonneg (x := 2 * Real.log a * x) (by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h3
    rw [Real.rpow_def_of_pos ha0]
    simpa [show Real.log a * (2 * x) = 2 * Real.log a * x by ring] using h3
  have hq_lb : M ^ 2 + 1 ≤ (a ^ (2 * x) - 1) / x := by
    have h1 : 2 * (Real.log a) ^ 2 * x ^ 2 ≤ a ^ (2 * x) - 1 := by
      have : 0 ≤ 2 * Real.log a * x := by positivity
      nlinarith
    have h2 : 2 * (Real.log a) ^ 2 * x ≤ (a ^ (2 * x) - 1) / x := by
      rw [le_div_iff₀ hx]
      linarith
    have h3 : 2 * (Real.log a) ^ 2 * x = M ^ 2 + 1 := by
      dsimp only [x]
      have hne : (2 * (Real.log a) ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    linarith
  linarith

end Witnesses

end HardySobolev
