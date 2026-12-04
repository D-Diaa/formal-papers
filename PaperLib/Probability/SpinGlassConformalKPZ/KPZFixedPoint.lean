module

public import PaperLib.Probability.SpinGlassConformalKPZ.KPZSpaces
public import PaperLib.Probability.SpinGlassConformalKPZ.TASEPCornerGrowth
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import PaperLib.Probability.SpinGlassConformalKPZ.BurgersKruzhkov
import PaperLib.Probability.SpinGlassConformalKPZ.BurgersUniqueness
import PaperLib.Probability.SpinGlassConformalKPZ.TasepHydrodynamic
import PaperLib.Probability.SpinGlassConformalKPZ.MeixnerEnsemble
import PaperLib.Probability.SpinGlassConformalKPZ.TracyWidomPainleve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Rost–Liggett Hydrodynamics, Johansson Tracy–Widom Fluctuations, and KPZ Scaling Transfer

Formalizes the Rost–Liggett–Rezakhanlou hydrodynamic limit of one-dimensional TASEP to the unique
Kruzhkov entropy weak solution of the inviscid Burgers equation
$\partial_t \rho + \partial_u(\rho(1 - \rho)) = 0$, Johansson's Tracy–Widom $F_{\mathrm{GUE}}$
fluctuation theorem for exponential directed last-passage percolation on $\mathbb{N}_{\ge 1}^2$
(identified with the Hastings–McLeod Painlevé II representation and the Airy kernel Fredholm
determinant), and conditional $1 : 2 : 3$ narrow-wedge scaling transfer and multi-time Markov
uniqueness for the KPZ fixed point on `UCHeight`.

## Main declarations

- **Special cases, sharpness checks, and conditional KPZ scaling transfer**:
  - Rost–Liggett: `tasepEmpiricalPairing_const_zero`, `tasepEmpiricalPairing_const_one`,
    `tasepRarefactionDensity_eq_of_abs_lt`,
    `exists_testFun_frozen_stepInitial_violates_rarefaction`.
  - Johansson LPP: `directedLastPassageTime_one_left`,
    `IsIIDExpOneWeights.measureReal_one_le_tasepCoupledCurrent_eq`,
    `not_isIIDExpOneWeights_const_one`, `johanssonNormalizedLPP_const_one`,
    `tendsto_johanssonNormalizedLPP_const_one_atBot`,
    `tendsto_measureReal_johanssonNormalizedLPP_const_one_eq_one`,
    `tendsto_johanssonScale_nhdsWithin_zero_atTop`.
  - KPZ fixed point: `tendstoInHypograph_kpzRescaledHeight_zero_stepInitial`,
    `fredholmDet_kpzFredholmDomainMeasure_fin_one_extendedAiryKernel`,
    `not_memUC_of_superlinear`, `not_tendstoInHypograph_flat_narrowWedge`,
    `IsKPZFixedPointProcess.identDistrib_of_map_eq`,
    `IsKPZFixedPointUniversal.identDistrib_narrowWedge_all_time`,
    `IsKPZFixedPointUniversal.narrowWedge_tracyWidomGUE_all_time`,
    `IsKPZFixedPointUniversal.narrowWedge_fredholmDet_all_time`.
- **Main theorems**: `rost_liggett_tasep_hydrodynamic_limit`, `johansson_exp_lpp_tracy_widom`.
- **Consequences & corollaries**:
  - `exists_unique_ae_kruzhkovEntropySolution`, `isKruzhkovEntropySolution_tasepRarefactionDensity`,
    `tendstoInMeasure_tasepEmpiricalPairing_stepInitial_rarefaction`.
  - `continuous_tracyWidomGUECdf_of_kpz`, `continuous_fredholmDet_airyKernel`,
    `tracyWidomGUECdf_pos_of_kpz`,
    `tendsto_diag_directedLastPassageTime_tracyWidomGUE`,
    `tendsto_diag_directedLastPassageTime_fredholmDet`.
  - `tendsto_tasepCoupledCurrent_tracyWidomGUE`,
    `tendsto_tasepCoupledCurrent_fredholmDet_airyKernel`.

## References

- H. Rost, *Nonequilibrium behaviour of a many particle process: density profile and local
  equilibria*, Z. Wahrsch. Verw. Gebiete **58** (1981), 41–53.
- T. M. Liggett, *Interacting Particle Systems*, Springer, 1985.
- F. Rezakhanlou, *Hydrodynamic limit for attractive particle systems on $\mathbb{Z}^d$*,
  Comm. Math. Phys. **140** (1991), 417–448.
- C. A. Tracy and H. Widom, *Level-spacing distributions and the Airy kernel*, Comm. Math. Phys.
  **159** (1994), 151–174.
- K. Johansson, *Shape fluctuations and random matrices*, Comm. Math. Phys. **209** (2000),
  437–476.
- K. Matetski, J. Quastel, and D. Remenik, *The KPZ fixed point*, Acta Math. **227** (2021),
  115–203.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal
open _root_.ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Special Cases, Sharpness Checks, and Conditional KPZ Scaling Transfer -/

section RostLiggettSpecialCases

/-- The empirical pairing vanishes identically on the empty occupation configuration
$\eta \equiv 0$. -/
theorem tasepEmpiricalPairing_const_zero (ε : ℝ) (φ : ℝ → ℝ) :
    tasepEmpiricalPairing ε φ (fun _ : ℤ ↦ 0) = 0 := by
  rw [tasepEmpiricalPairing_def]; simp

/-- On the stationary all-ones TASEP configuration $\eta \equiv 1$, the rescaled empirical pairing
reduces to the Riemann sum $\varepsilon \sum_{x \in \mathbb{Z}} \varphi(\varepsilon x)$. -/
theorem tasepEmpiricalPairing_const_one (ε : ℝ) (φ : ℝ → ℝ) :
    tasepEmpiricalPairing ε φ (fun _ : ℤ ↦ 1) = ε * ∑' x : ℤ, φ (ε * (x : ℝ)) := by
  rw [tasepEmpiricalPairing_def]; simp

/-- Inside the open rarefaction cone $|u| < t$ ($t > 0$), `tasepRarefactionDensity t u` equals
$(1 - u / t) / 2$. -/
theorem tasepRarefactionDensity_eq_of_abs_lt {t u : ℝ} (ht : 0 < t) (hu : |u| < t) :
    tasepRarefactionDensity t u = (1 - u / t) / 2 := by
  have hbd := abs_lt.mp hu
  have h0 : 0 ≤ (1 - u / t) / 2 := by linarith [(div_lt_one ht).mpr hbd.2]
  have h1 : (1 - u / t) / 2 ≤ 1 := by
    have : -1 < u / t := (lt_div_iff₀ ht).mpr (by linarith [hbd.1]); linarith
  rw [tasepRarefactionDensity_of_pos ht, max_eq_right h0, min_eq_right h1]

/-- Dropping the `IsTASEPProcess` dynamics hypothesis breaks the hydrodynamic limit even for step
initial data: there exists a continuous compactly supported test function
$\varphi \in C_c(\mathbb{R})$ such that the frozen step process $\eta_t \equiv \eta_0$ fails
`IsTASEPProcess` and has identically vanishing empirical pairing
`tasepEmpiricalPairing ε φ tasepStepInitial = 0` for all $\varepsilon > 0$, while the rarefaction
limit integral $\int \varphi(u) \rho_{\mathrm{raref}}(1, u)\,du$ is strictly positive, so the
empirical pairings fail to converge in measure to the hydrodynamic integral. -/
theorem exists_testFun_frozen_stepInitial_violates_rarefaction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ HasCompactSupport φ ∧
      ¬ IsTASEPProcess μ (fun _ _ ↦ tasepStepInitial) ∧
      (∀ ε : ℝ, 0 < ε → tasepEmpiricalPairing ε φ tasepStepInitial = 0) ∧
      0 < (∫ u : ℝ, φ u * tasepRarefactionDensity 1 u) ∧
      ¬ TendstoInMeasure μ (fun ε (_ : Ω) ↦ tasepEmpiricalPairing ε φ tasepStepInitial)
        (nhdsWithin 0 (Ioi 0)) (fun _ ↦ ∫ u : ℝ, φ u * tasepRarefactionDensity 1 u) := by
  let φ : ℝ → ℝ := fun u ↦ max 0 (1 / 4 - |u - 1 / 4|)
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hφ_supp_sub : Function.support φ ⊆ Icc (0 : ℝ) (1 / 2) := fun u hu ↦ by
    simp only [Function.mem_support, φ] at hu
    have hpos : 0 < 1 / 4 - |u - 1 / 4| := by
      by_contra hle; exact hu (max_eq_left (not_lt.mp hle))
    have habs := abs_lt.mp (by linarith : |u - 1 / 4| < 1 / 4)
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hφ_supp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hφ_supp_sub
  have hφ_zero_of_le : ∀ u : ℝ, u ≤ 0 → φ u = 0 := fun u hu ↦ by
    dsimp only [φ]; rw [abs_of_neg (by linarith : u - 1 / 4 < 0)]; exact max_eq_left (by linarith)
  have hpair : ∀ ε : ℝ, 0 < ε → tasepEmpiricalPairing ε φ tasepStepInitial = 0 := fun ε hε ↦ by
    rw [tasepEmpiricalPairing_def]
    have hterm : ∀ x : ℤ, φ (ε * (x : ℝ)) * (tasepStepInitial x : ℝ) = 0 := fun x ↦ by
      rcases le_or_gt x 0 with hx | hx
      · have hle : ε * (x : ℝ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hε.le (Int.cast_nonpos.mpr hx)
        rw [hφ_zero_of_le _ hle, zero_mul]
      · rw [tasepStepInitial_of_pos hx]; simp
    simp [hterm]
  have hint_pos : 0 < ∫ u : ℝ, φ u * tasepRarefactionDensity 1 u := by
    have hcont_f : Continuous (fun u : ℝ ↦ φ u * tasepRarefactionDensity 1 u) := by
      refine hφ_cont.mul ?_
      have heq : tasepRarefactionDensity 1 =
          fun u ↦ min 1 (max 0 ((1 - u / 1) / 2)) :=
        funext fun u ↦ tasepRarefactionDensity_of_pos one_pos u
      rw [heq]; fun_prop
    have hint_f : Integrable (fun u : ℝ ↦ φ u * tasepRarefactionDensity 1 u) :=
      hcont_f.integrable_of_hasCompactSupport (hφ_supp.mul_right)
    have hnn : ∀ u : ℝ, 0 ≤ φ u * tasepRarefactionDensity 1 u := fun u ↦
      mul_nonneg (le_max_left _ _) (tasepRarefactionDensity_mem_Icc 1 u).1
    have hsub : (∫ u in Icc (1 / 8 : ℝ) (3 / 8), φ u * tasepRarefactionDensity 1 u) ≤
        ∫ u : ℝ, φ u * tasepRarefactionDensity 1 u :=
      setIntegral_le_integral hint_f (Eventually.of_forall hnn)
    have hlow : (∫ _ in Icc (1 / 8 : ℝ) (3 / 8), (1 / 32 : ℝ)) ≤
        ∫ u in Icc (1 / 8 : ℝ) (3 / 8), φ u * tasepRarefactionDensity 1 u := by
      have hfin : volume (Icc (1 / 8 : ℝ) (3 / 8)) ≠ ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
      refine setIntegral_mono_on (integrableOn_const hfin)
        hint_f.integrableOn measurableSet_Icc fun u hu ↦ ?_
      have hφ_ge : (1 / 8 : ℝ) ≤ φ u := by
        refine le_trans ?_ (le_max_right _ _)
        have habs : |u - 1 / 4| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        linarith
      have hρ_ge : (1 / 4 : ℝ) ≤ tasepRarefactionDensity 1 u := by
        rw [tasepRarefactionDensity_eq_of_abs_lt one_pos
          (abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)]
        linarith [hu.2]
      nlinarith
    have hconst : (∫ _ in Icc (1 / 8 : ℝ) (3 / 8), (1 / 32 : ℝ)) = 1 / 128 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    linarith
  refine ⟨φ, hφ_cont, hφ_supp, not_isTASEPProcess_frozen_stepInitial μ, hpair, hint_pos, ?_⟩
  intro htend
  set I : ℝ := ∫ u : ℝ, φ u * tasepRarefactionDensity 1 u
  have hlim := htend (ENNReal.ofReal (I / 2)) (ENNReal.ofReal_pos.mpr (half_pos hint_pos))
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      μ {ω : Ω | ENNReal.ofReal (I / 2) ≤ edist (tasepEmpiricalPairing ε φ tasepStepInitial) I} =
        1 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hpair ε hε]
    have hset : {ω : Ω | ENNReal.ofReal (I / 2) ≤ edist (0 : ℝ) I} = Set.univ := by
      ext ω; simp only [mem_ofPred, mem_univ, iff_true, edist_dist, Real.dist_eq, zero_sub,
        abs_neg, abs_of_pos hint_pos]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [hset, measure_univ]
  have h10 : (1 : ℝ≥0∞) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) hlim
  exact one_ne_zero h10

end RostLiggettSpecialCases

section JohanssonSpecialCases

/-- Exact first-column sum formula $L(1, N) = \sum_{k=0}^{N-1} W(1, k + 1)$ complementing
`directedLastPassageTime_one_right`. -/
theorem directedLastPassageTime_one_left (W : ℕ → ℕ → ℝ) (N : ℕ) :
    directedLastPassageTime W 1 N = ∑ k ∈ Finset.range N, W 1 (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [directedLastPassageTime_one_succ, ih, ← Finset.sum_range_succ]

/-- Exact $N = 1$ finite-time step-initial TASEP origin-current survival probability
$\mathbb{P}(J_t \ge 1) = 1 - e^{-t}$ for all $t \ge 0$, combining exact finite-$N$ Rost duality
with the $1 \times 1$ $\mathrm{Exp}(1)$ law. -/
theorem IsIIDExpOneWeights.measureReal_one_le_tasepCoupledCurrent_eq {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → ℕ → ℕ → ℝ} (hW : IsIIDExpOneWeights μ W)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 1 ≤ tasepCoupledCurrent (W ω) t} = 1 - Real.exp (-t) := by
  rw [hW.measureReal_le_tasepCoupledCurrent_eq t le_rfl,
    hW.measureReal_directedLastPassageTime_one_one_le ht]

/-- Deterministic unit weights $W \equiv 1$ do not satisfy `IsIIDExpOneWeights`. -/
theorem not_isIIDExpOneWeights_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    ¬ IsIIDExpOneWeights μ (fun _ _ _ ↦ (1 : ℝ)) := by
  intro hW
  have hgt := hW.measure_gt_eq (t := 1) zero_le_one le_rfl le_rfl
  simp only [lt_self_iff_false, Set.ofPred_false, measure_empty] at hgt
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos (-1))).ne hgt

/-- Exact value of `johanssonNormalizedLPP` at $\gamma = 1$ for deterministic unit weights
$W \equiv 1$ and $N \ge 1$. -/
theorem johanssonNormalizedLPP_const_one {N : ℕ} (hN : 1 ≤ N) :
    johanssonNormalizedLPP (fun _ _ ↦ (1 : ℝ)) 1 N =
      (-(2 * (N : ℝ) + 1)) / ((2 : ℝ) ^ ((4 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  rw [johanssonNormalizedLPP_one, directedLastPassageTime_const_one hN hN]
  have hcast : ((N + N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N + N), Nat.cast_add, Nat.cast_one]; ring
  rw [hcast]; congr 1; ring

/-- Under deterministic unit weights $W \equiv 1$ at $\gamma = 1$, the Johansson-rescaled LPP
statistic diverges to $-\infty$ as $N \to \infty$. -/
theorem tendsto_johanssonNormalizedLPP_const_one_atBot :
    Tendsto (fun N : ℕ ↦ johanssonNormalizedLPP (fun _ _ ↦ (1 : ℝ)) 1 N) atTop atBot := by
  have hpow : Tendsto (fun N : ℕ ↦ -((2 : ℝ) / (2 : ℝ) ^ ((4 : ℝ) / 3)) *
      (N : ℝ) ^ ((2 : ℝ) / 3)) atTop atBot := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp
      (h1.const_mul_atTop (by positivity : (0 : ℝ) < (2 : ℝ) / (2 : ℝ) ^ ((4 : ℝ) / 3)))
  refine tendsto_atBot_mono' atTop ?_ hpow
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  rw [johanssonNormalizedLPP_const_one hN]
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : 0 < (2 : ℝ) ^ ((4 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hsplit : (N : ℝ) = (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hNp]; norm_num
  have hrew : -((2 : ℝ) / (2 : ℝ) ^ ((4 : ℝ) / 3)) * (N : ℝ) ^ ((2 : ℝ) / 3) =
      (-(2 * (N : ℝ))) / ((2 : ℝ) ^ ((4 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
    have h2 : (2 : ℝ) ^ ((4 : ℝ) / 3) ≠ 0 := by positivity
    have hN13 : (N : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := by positivity
    calc -((2 : ℝ) / (2 : ℝ) ^ ((4 : ℝ) / 3)) * (N : ℝ) ^ ((2 : ℝ) / 3)
        = (-(2 * ((N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)))) /
            ((2 : ℝ) ^ ((4 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
          field_simp [h2, hN13]
      _ = (-(2 * (N : ℝ))) / ((2 : ℝ) ^ ((4 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
          rw [← hsplit]
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- Under deterministic unit weights $W \equiv 1$ on any probability space, the Johansson-rescaled
CDF converges identically to $1$ at every $s \in \mathbb{R}$, violating convergence to any
non-degenerate Tracy–Widom distribution. -/
theorem tendsto_measureReal_johanssonNormalizedLPP_const_one_eq_one {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℝ) :
    Tendsto (fun N : ℕ ↦ μ.real {_ω : Ω | johanssonNormalizedLPP (fun _ _ ↦ (1 : ℝ)) 1 N ≤ s})
      atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_johanssonNormalizedLPP_const_one_atBot.eventually
    (eventually_le_atBot s)] with N hN
  have hset : {_ω : Ω | johanssonNormalizedLPP (fun _ _ ↦ (1 : ℝ)) 1 N ≤ s} = Set.univ := by
    ext _; simp [hN]
  rw [hset, probReal_univ]

/-- As the aspect ratio $\gamma \to 0^+$, the Johansson fluctuation scale
$\sigma(\gamma) = \gamma^{-1/6}(1 + \sqrt{\gamma})^{4/3}$ diverges to $+\infty$. -/
theorem tendsto_johanssonScale_nhdsWithin_zero_atTop :
    Tendsto johanssonScale (nhdsWithin 0 (Ioi 0)) atTop := by
  have h1 : Tendsto (fun γ : ℝ ↦ γ ^ (-(1 / 6 : ℝ))) (nhdsWithin 0 (Ioi 0)) atTop := by
    have hpow : Tendsto (fun γ : ℝ ↦ γ ^ (1 / 6 : ℝ))
        (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun γ : ℝ ↦ γ ^ (1 / 6 : ℝ)) :=
          Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 6)
        simpa [Real.zero_rpow (by norm_num : (1 / 6 : ℝ) ≠ 0)] using
          (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with γ hγ
        exact Real.rpow_pos_of_pos hγ _
    refine (tendsto_inv_nhdsGT_zero.comp hpow).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact (Real.rpow_neg hγ.le _).symm
  have h2 : Tendsto (fun γ : ℝ ↦ (1 + Real.sqrt γ) ^ ((4 : ℝ) / 3))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hc : Continuous (fun γ : ℝ ↦ (1 + Real.sqrt γ) ^ ((4 : ℝ) / 3)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [funext johanssonScale_def] using Filter.Tendsto.atTop_mul_pos zero_lt_one h1 h2

end JohanssonSpecialCases

section KPZFixedPointScaling

/-- At $t = 0$, the $1 : 2 : 3$ KPZ-rescaled height profile of any step-initial TASEP trajectory
converges in hypograph along $\varepsilon_n = (n + 1)^{-1} \downarrow 0$ to the narrow wedge
`narrowWedgeUC`. -/
theorem tendstoInHypograph_kpzRescaledHeight_zero_stepInitial (h : ℝ → ℤ → ℤ)
    (h0 : h 0 = tasepHeightProfile tasepStepInitial) :
    TendstoInHypograph
      (fun n : ℕ ↦ kpzRescaledHeight ((n + 1 : ℝ)⁻¹) h 0) narrowWedgeUC := by
  simp_rw [kpzRescaledHeight_zero, h0]
  exact tendstoInHypograph_kpzRescaledInitialHeight_stepInitial

/-- Exact single-point ($m = 1$) reduction of the extended Airy kernel Fredholm determinant on
`kpzFredholmDomainMeasure ![s]` to the scalar Airy integral operator on $(s, \infty)$. -/
theorem fredholmDet_kpzFredholmDomainMeasure_fin_one_extendedAiryKernel (x : Fin 1 → ℝ) (s : ℝ) :
    fredholmDet (kpzFredholmDomainMeasure (![s] : Fin 1 → ℝ))
      (fun p q ↦ extendedAiryKernel (x p.1) p.2 (x q.1) q.2) =
    fredholmDet (volume.restrict (Ioi s))
      (fun u v : ℝ ↦ ∫ w in Ioi (0 : ℝ), Real.airyAi (u + w) * Real.airyAi (v + w)) := by
  rw [fredholmDet_kpzFredholmDomainMeasure_fin_one]
  simp only [Matrix.cons_val_fin_one]
  congr 1; ext u v; exact extendedAiryKernel_diag (x 0) u v

/-- Any superlinear profile $f(x) / (1 + |x|) \to +\infty$ as $x \to +\infty$ fails the linear
growth bound of `MemUC` (generalizing `not_memUC_sq`). -/
theorem not_memUC_of_superlinear {f : ℝ → ℝ}
    (hf : Tendsto (fun x : ℝ ↦ f x / (1 + |x|)) atTop atTop) :
    ¬ MemUC (fun x : ℝ ↦ (f x : WithBot ℝ)) := by
  intro hmem
  obtain ⟨_, _, C, hC, hbd⟩ := (memUC_iff _).mp hmem
  obtain ⟨x, hx⟩ := (hf.eventually (eventually_gt_atTop C)).exists
  have h1 : f x ≤ C * (1 + |x|) := WithBot.coe_le_coe.mp (hbd x)
  have h2 : C * (1 + |x|) < f x := (lt_div_iff₀ (by positivity : 0 < 1 + |x|)).mp hx
  linarith

/-- The constant flat sequence does not converge in hypograph to `narrowWedgeUC`, witnessing
hypograph separation between `flatHeight` and `narrowWedgeHeight`. -/
theorem not_tendstoInHypograph_flat_narrowWedge :
    ¬ TendstoInHypograph (fun _ : ℕ ↦ flatUC) narrowWedgeUC := by
  intro ht
  have h1 := ((tendstoInHypograph_iff _ _).mp ht).1 1 2 one_lt_two
  have hbot : (⨆ x : Icc (1 : ℝ) 2, withBotToEReal (narrowWedgeUC x)) = ⊥ :=
    iSup_eq_bot.mpr fun ⟨x, hx⟩ ↦ by
      rw [narrowWedgeUC_of_ne (by linarith [hx.1] : x ≠ 0), withBotToEReal_bot]
  have hzero : (⨆ x : Icc (1 : ℝ) 2, withBotToEReal (flatUC x)) = (0 : EReal) :=
    le_antisymm
      (iSup_le fun _ ↦ by rw [flatUC_apply, withBotToEReal_coe, EReal.coe_zero])
      (le_iSup_of_le ⟨1, ⟨le_rfl, one_le_two⟩⟩
        (by rw [flatUC_apply, withBotToEReal_coe, EReal.coe_zero]))
  rw [hzero, hbot, limsup_const] at h1
  exact not_lt_of_ge h1 (EReal.bot_lt_coe 0)

/-- Conditional narrow-wedge scaling transfer: for any universal KPZ fixed point
`IsKPZFixedPointUniversal τ μ frakH` and stationary $\mathrm{Airy}_2$ profile at $t = 1$,
the parabolically shifted and $t^{1/3}$-rescaled height $t^{-1/3}(\mathfrak{h}_t(x) + x^2 / t)$
is identically distributed to $\mathcal{A}_2(t^{-2/3} x)$ for every $t > 0$ and $x \in \mathbb{R}$.
-/
theorem IsKPZFixedPointUniversal.identDistrib_narrowWedge_all_time.{u}
    {τ : TopologicalSpace UCHeight} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {frakH : UCHeight → ℝ → Ω → UCHeight} (hKPZ : IsKPZFixedPointUniversal τ μ frakH)
    {𝒜₂ : Ω → ℝ → ℝ} (hnw1 : ∀ ω y, (frakH narrowWedgeHeight 1 ω).1 y = ↑(𝒜₂ ω y - y ^ 2))
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    IdentDistrib
      (fun ω ↦ withBotToEReal (WithBot.map (fun z ↦ (z + x ^ 2 / t) / t ^ (1 / 3 : ℝ))
        ((frakH narrowWedgeHeight t ω).1 x)))
      (fun ω ↦ (𝒜₂ ω (t ^ (-(2 / 3 : ℝ)) * x) : EReal)) μ μ := by
  let α : ℝ := t ^ (1 / 3 : ℝ)
  have hα : 0 < α := Real.rpow_pos_of_pos ht _
  have hα3 : α ^ 3 * 1 = t := by
    dsimp only [α]; rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  let y : ℝ := t ^ (-(2 / 3 : ℝ)) * x
  have hα2y : α ^ 2 * y = x := by
    dsimp only [α, y]
    rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]; norm_num
  have hnw : kpzHeightScale α⁻¹ (inv_pos.mpr hα) narrowWedgeHeight = narrowWedgeHeight :=
    kpzHeightScale_narrowWedgeHeight (inv_pos.mpr hα)
  have hid1 := (hKPZ.identDistrib_scale_eval α hα narrowWedgeHeight 1 (fun _ ↦ 1) (fun _ ↦ y)
    (fun _ ↦ zero_le_one)).comp (measurable_pi_apply (0 : Fin 1))
  have hm_add : Monotone (fun z : EReal ↦ z + (y ^ 2 : ℝ)) := fun _ _ h ↦ add_le_add_left h _
  have hid2 := hid1.comp hm_add.measurable
  have heq1 : ((fun z : EReal ↦ z + (y ^ 2 : ℝ)) ∘ (fun f : Fin 1 → EReal ↦ f 0) ∘
      fun ω (_ : Fin 1) ↦ withBotToEReal
        ((kpzHeightScale α hα
          (frakH (kpzHeightScale α⁻¹ (inv_pos.mpr hα) narrowWedgeHeight) (α ^ 3 * 1) ω)).1 y)) =
      fun ω ↦ withBotToEReal (WithBot.map (fun z ↦ (z + x ^ 2 / t) / t ^ (1 / 3 : ℝ))
        ((frakH narrowWedgeHeight t ω).1 x)) := by
    ext ω
    simp only [Function.comp_apply, hnw, hα3, kpzHeightScale_val, kpzSpatialScale_def, hα2y]
    cases hval : (frakH narrowWedgeHeight t ω).1 x with
    | bot => simp [withBotToEReal_bot]
    | coe z =>
      simp only [WithBot.map_coe, withBotToEReal_coe, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      have hy2 : y ^ 2 = α⁻¹ * (x ^ 2 / t) := by
        dsimp only [y, α]
        have h1 : (t ^ (-(2 / 3 : ℝ)) * x) ^ 2 = t ^ (-(4 / 3 : ℝ)) * x ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht.le]; norm_num
        have h2 : (t ^ (1 / 3 : ℝ))⁻¹ * (x ^ 2 / t) = t ^ (-(4 / 3 : ℝ)) * x ^ 2 :=
          calc (t ^ (1 / 3 : ℝ))⁻¹ * (x ^ 2 / t)
              = t ^ (-(1 / 3 : ℝ)) * t⁻¹ * x ^ 2 := by rw [← Real.rpow_neg ht.le]; ring
            _ = t ^ (-(4 / 3 : ℝ)) * x ^ 2 := by
              rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]; norm_num
        rw [h1, h2]
      rw [hy2, div_eq_inv_mul]; ring
  have heq2 : ((fun z : EReal ↦ z + (y ^ 2 : ℝ)) ∘ (fun f : Fin 1 → EReal ↦ f 0) ∘
      fun ω (_ : Fin 1) ↦ withBotToEReal ((frakH narrowWedgeHeight 1 ω).1 y)) =
      fun ω ↦ (𝒜₂ ω y : EReal) := by
    ext ω; dsimp only [Function.comp_apply]
    rw [hnw1, withBotToEReal_coe, ← EReal.coe_add]; congr 1; ring
  rwa [heq1, heq2] at hid2

/-- Conditional narrow-wedge $t^{1/3}$ Tracy–Widom GUE marginals: for any universal KPZ fixed
point `IsKPZFixedPointUniversal τ μ frakH`, every $t > 0$, $x \in \mathbb{R}$, and
$s \in \mathbb{R}$, $\mathbb{P}(\mathfrak{h}_t(x) \le s t^{1/3} - x^2 / t) = F_{\mathrm{GUE}}(s)$.
-/
theorem IsKPZFixedPointUniversal.narrowWedge_tracyWidomGUE_all_time.{u}
    {τ : TopologicalSpace UCHeight} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {frakH : UCHeight → ℝ → Ω → UCHeight} (hKPZ : IsKPZFixedPointUniversal τ μ frakH)
    {t : ℝ} (ht : 0 < t) (x s : ℝ) :
    μ.real {ω | (frakH narrowWedgeHeight t ω).1 x ≤
      ((s * t ^ (1 / 3 : ℝ) - x ^ 2 / t : ℝ) : WithBot ℝ)} = tracyWidomGUECdf s := by
  obtain ⟨𝒜₂, h𝒜, hnw1⟩ := hKPZ.exists_stationaryAiry2
  have htp : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
  have hid := IsKPZFixedPointUniversal.identDistrib_narrowWedge_all_time hKPZ hnw1 ht x
  have hm := hid.measure_mem_eq (s := Iic (s : EReal)) measurableSet_Iic
  have hmr : μ.real {ω | withBotToEReal (WithBot.map (fun z ↦ (z + x ^ 2 / t) / t ^ (1 / 3 : ℝ))
      ((frakH narrowWedgeHeight t ω).1 x)) ≤ (s : EReal)} =
      μ.real {ω | 𝒜₂ ω (t ^ (-(2 / 3 : ℝ)) * x) ≤ s} := by
    have hset : {ω | (𝒜₂ ω (t ^ (-(2 / 3 : ℝ)) * x) : EReal) ∈ Iic (s : EReal)} =
        {ω | 𝒜₂ ω (t ^ (-(2 / 3 : ℝ)) * x) ≤ s} := by ext ω; simp [mem_Iic]
    simpa [Measure.real, preimage, mem_Iic, hset] using congrArg ENNReal.toReal hm
  have hlhs : {ω | (frakH narrowWedgeHeight t ω).1 x ≤
        ((s * t ^ (1 / 3 : ℝ) - x ^ 2 / t : ℝ) : WithBot ℝ)} =
      {ω | withBotToEReal (WithBot.map (fun z ↦ (z + x ^ 2 / t) / t ^ (1 / 3 : ℝ))
        ((frakH narrowWedgeHeight t ω).1 x)) ≤ (s : EReal)} := by
    ext ω; simp only [mem_ofPred]
    cases hval : (frakH narrowWedgeHeight t ω).1 x with
    | bot => simp [withBotToEReal_bot]
    | coe z =>
      simp only [WithBot.coe_le_coe, WithBot.map_coe, withBotToEReal_coe, EReal.coe_le_coe_iff,
        div_le_iff₀ htp]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hlhs, hmr, h𝒜.measureReal_le_eq_tracyWidomGUECdf]

/-- Conditional narrow-wedge $t^{1/3}$ Airy Fredholm determinant marginals for any universal KPZ
fixed point `IsKPZFixedPointUniversal τ μ frakH`. -/
theorem IsKPZFixedPointUniversal.narrowWedge_fredholmDet_all_time.{u}
    {τ : TopologicalSpace UCHeight} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {frakH : UCHeight → ℝ → Ω → UCHeight} (hKPZ : IsKPZFixedPointUniversal τ μ frakH)
    {t : ℝ} (ht : 0 < t) (x s : ℝ) :
    μ.real {ω | (frakH narrowWedgeHeight t ω).1 x ≤
      ((s * t ^ (1 / 3 : ℝ) - x ^ 2 / t : ℝ) : WithBot ℝ)} =
    fredholmDet (volume.restrict (Ioi s)) (fun u v : ℝ ↦ (airyKernel (u : ℂ) (v : ℂ)).re) := by
  rw [IsKPZFixedPointUniversal.narrowWedge_tracyWidomGUE_all_time hKPZ ht x s,
    fredholmDet_airyKernel_eq_tracyWidomGUECdf]

private lemma identDistrib_strictMono_of_markov.{u, v}
    {α : Type*} [MeasurableSpace α] {Ω : Type u} {Ω' : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : α → ℝ → Ω → α} {Y : α → ℝ → Ω' → α}
    (hX_meas : ∀ a t, 0 ≤ t → Measurable (X a t))
    (hY_meas : ∀ a t, 0 ≤ t → Measurable (Y a t))
    (hX_ker : ∀ t, 0 < t → ∀ E, MeasurableSet E → Measurable (fun a ↦ μ.real {ω | X a t ω ∈ E}))
    (hX_mkv : ∀ (a : α) (k : ℕ) (s : Fin k → ℝ) (u t : ℝ),
      (∀ i, 0 ≤ s i ∧ s i ≤ u) → 0 ≤ u → 0 < t →
      ∀ A : Set (Fin k → α), MeasurableSet A → ∀ E : Set α, MeasurableSet E →
        μ.real {ω | (fun i ↦ X a (s i) ω) ∈ A ∧ X a (u + t) ω ∈ E} =
          ∫ ω' in {ω | (fun i ↦ X a (s i) ω) ∈ A}, μ.real {ω | X (X a u ω') t ω ∈ E} ∂μ)
    (hY_mkv : ∀ (a : α) (k : ℕ) (s : Fin k → ℝ) (u t : ℝ),
      (∀ i, 0 ≤ s i ∧ s i ≤ u) → 0 ≤ u → 0 < t →
      ∀ A : Set (Fin k → α), MeasurableSet A → ∀ E : Set α, MeasurableSet E →
        μ'.real {ω | (fun i ↦ Y a (s i) ω) ∈ A ∧ Y a (u + t) ω ∈ E} =
          ∫ ω' in {ω | (fun i ↦ Y a (s i) ω) ∈ A}, μ'.real {ω | Y (Y a u ω') t ω ∈ E} ∂μ')
    (h1 : ∀ a t, 0 ≤ t → Measure.map (X a t) μ = Measure.map (Y a t) μ')
    (a : α) : ∀ (n : ℕ) (s : Fin n → ℝ), StrictMono s → (∀ i, 0 ≤ s i) →
      IdentDistrib (fun ω i ↦ X a (s i) ω) (fun ω' i ↦ Y a (s i) ω') μ μ'
  | 0, s, _, _ => by
    have hXm : Measurable (fun ω (i : Fin 0) ↦ X a (s i) ω) :=
      measurable_pi_iff.mpr fun i ↦ i.elim0
    have hYm : Measurable (fun ω' (i : Fin 0) ↦ Y a (s i) ω') :=
      measurable_pi_iff.mpr fun i ↦ i.elim0
    refine ⟨hXm.aemeasurable, hYm.aemeasurable, Measure.ext fun S hS ↦ ?_⟩
    by_cases hmem : (Fin.elim0 : Fin 0 → α) ∈ S
    · have hSu : S = univ := eq_univ_of_forall fun f ↦ by rwa [Subsingleton.elim f Fin.elim0]
      simp [hSu]
    · have hSe : S = ∅ := eq_empty_iff_forall_notMem.mpr fun f hf ↦
        hmem (Subsingleton.elim Fin.elim0 f ▸ hf)
      simp [hSe]
  | 1, s, _, hs0 => by
    have h0 : IdentDistrib (X a (s 0)) (Y a (s 0)) μ μ' :=
      ⟨(hX_meas a (s 0) (hs0 0)).aemeasurable, (hY_meas a (s 0) (hs0 0)).aemeasurable,
        h1 a (s 0) (hs0 0)⟩
    have hcomp := h0.comp (measurable_pi_iff.mpr fun _ : Fin 1 ↦ measurable_id)
    have hXeq : ((fun (x : α) (_ : Fin 1) ↦ id x) ∘ X a (s 0)) = fun ω i ↦ X a (s i) ω := by
      ext ω i; rw [Subsingleton.elim i 0]; rfl
    have hYeq : ((fun (x : α) (_ : Fin 1) ↦ id x) ∘ Y a (s 0)) = fun ω' i ↦ Y a (s i) ω' := by
      ext ω' i; rw [Subsingleton.elim i 0]; rfl
    rwa [hXeq, hYeq] at hcomp
  | m + 2, s, hs, hs0 => by
    let s_init : Fin (m + 1) → ℝ := fun i ↦ s i.castSucc
    let u : ℝ := s (Fin.last m).castSucc
    let t : ℝ := s (Fin.last (m + 1)) - u
    have hs_init_mono : StrictMono s_init :=
      fun _ _ hij ↦ hs (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hs_init_nn : ∀ i, 0 ≤ s_init i := fun i ↦ hs0 i.castSucc
    have hs_init_le : ∀ i, 0 ≤ s_init i ∧ s_init i ≤ u := fun i ↦
      ⟨hs_init_nn i, hs.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))⟩
    have hu : 0 ≤ u := hs0 _
    have ht : 0 < t := sub_pos.mpr (hs (Fin.castSucc_lt_last _))
    have hut : u + t = s (Fin.last (m + 1)) := add_sub_cancel u _
    have hIH := identDistrib_strictMono_of_markov hX_meas hY_meas hX_ker hX_mkv hY_mkv h1 a
      (m + 1) s_init hs_init_mono hs_init_nn
    let FX : Ω → Fin (m + 1) → α := fun ω i ↦ X a (s_init i) ω
    let FY : Ω' → Fin (m + 1) → α := fun ω' i ↦ Y a (s_init i) ω'
    let GX : Ω → α := X a (u + t)
    let GY : Ω' → α := Y a (u + t)
    have hFXm : Measurable FX := measurable_pi_iff.mpr fun i ↦ hX_meas a (s_init i) (hs_init_nn i)
    have hFYm : Measurable FY := measurable_pi_iff.mpr fun i ↦ hY_meas a (s_init i) (hs_init_nn i)
    have hGXm : Measurable GX := hX_meas a (u + t) (by linarith)
    have hGYm : Measurable GY := hY_meas a (u + t) (by linarith)
    have hpair_eq : Measure.map (fun ω ↦ (FX ω, GX ω)) μ =
        Measure.map (fun ω' ↦ (FY ω', GY ω')) μ' := by
      refine Measure.ext_of_generateFrom_of_iUnion
        (image2 (· ×ˢ ·) {A : Set (Fin (m + 1) → α) | MeasurableSet A}
          {E : Set α | MeasurableSet E})
        (fun _ ↦ univ ×ˢ univ) generateFrom_prod.symm isPiSystem_prod
        (by rw [univ_prod_univ, iUnion_const])
        (fun _ ↦ mem_image2_of_mem (mem_ofPred.mpr MeasurableSet.univ)
          (mem_ofPred.mpr MeasurableSet.univ))
        (fun _ ↦ by
          rw [Measure.map_apply (hFXm.prodMk hGXm) (MeasurableSet.univ.prod MeasurableSet.univ)]
          exact measure_ne_top μ _) ?_
      rintro _ ⟨A, hA, E, hE, rfl⟩
      rw [Measure.map_apply (hFXm.prodMk hGXm) (hA.prod hE),
        Measure.map_apply (hFYm.prodMk hGYm) (hA.prod hE),
        ← ENNReal.ofReal_toReal (measure_ne_top μ _),
        ← ENNReal.ofReal_toReal (measure_ne_top μ' _)]
      congr 1
      change μ.real {ω | FX ω ∈ A ∧ GX ω ∈ E} = μ'.real {ω' | FY ω' ∈ A ∧ GY ω' ∈ E}
      let f : (Fin (m + 1) → α) → ℝ := fun z ↦ μ.real {ω | X (z (Fin.last m)) t ω ∈ E}
      let f' : (Fin (m + 1) → α) → ℝ := fun z ↦ μ'.real {ω | Y (z (Fin.last m)) t ω ∈ E}
      have hff' : f = f' := funext fun z ↦ by
        have hmE := congrArg (fun ν ↦ (ν E).toReal) (h1 (z (Fin.last m)) t ht.le)
        simpa only [f, f', Measure.map_apply (hX_meas _ _ ht.le) hE,
          Measure.map_apply (hY_meas _ _ ht.le) hE, Measure.real_def, preimage] using hmE
      have hf_meas : Measurable f := (hX_ker t ht E hE).comp (measurable_pi_apply (Fin.last m))
      have hFX_int : ∫ y in A, f y ∂Measure.map FX μ =
          ∫ ω' in {ω | FX ω ∈ A}, μ.real {ω | X (X a u ω') t ω ∈ E} ∂μ :=
        setIntegral_map hA hf_meas.aestronglyMeasurable hFXm.aemeasurable
      have hFY_int : ∫ y in A, f' y ∂Measure.map FY μ' =
          ∫ ω' in {ω' | FY ω' ∈ A}, μ'.real {ω | Y (Y a u ω') t ω ∈ E} ∂μ' :=
        setIntegral_map hA (hff' ▸ hf_meas).aestronglyMeasurable hFYm.aemeasurable
      calc μ.real {ω | FX ω ∈ A ∧ GX ω ∈ E}
          = ∫ ω' in {ω | FX ω ∈ A}, μ.real {ω | X (X a u ω') t ω ∈ E} ∂μ :=
            hX_mkv a (m + 1) s_init u t hs_init_le hu ht A hA E hE
        _ = ∫ y in A, f y ∂Measure.map FX μ := hFX_int.symm
        _ = ∫ y in A, f' y ∂Measure.map FY μ' := by rw [hff', hIH.map_eq]
        _ = ∫ ω' in {ω' | FY ω' ∈ A}, μ'.real {ω | Y (Y a u ω') t ω ∈ E} ∂μ' := hFY_int
        _ = μ'.real {ω' | FY ω' ∈ A ∧ GY ω' ∈ E} :=
            (hY_mkv a (m + 1) s_init u t hs_init_le hu ht A hA E hE).symm
    have hpair : IdentDistrib (fun ω ↦ (FX ω, GX ω)) (fun ω' ↦ (FY ω', GY ω')) μ μ' :=
      ⟨(hFXm.prodMk hGXm).aemeasurable, (hFYm.prodMk hGYm).aemeasurable, hpair_eq⟩
    let snocMap : (Fin (m + 1) → α) × α → Fin (m + 2) → α := fun p ↦ Fin.snoc p.1 p.2
    have hsnoc_meas : Measurable snocMap :=
      measurable_pi_iff.mpr fun i ↦
        Fin.lastCases (motive := fun i ↦ Measurable fun p ↦ snocMap p i)
          (by simpa only [snocMap, Fin.snoc_last] using measurable_snd)
          (fun j ↦ by
            simp only [snocMap, Fin.snoc_castSucc]
            exact (measurable_pi_apply j).comp measurable_fst)
          i
    have hcomp := hpair.comp hsnoc_meas
    have hXeq : (snocMap ∘ fun ω ↦ (FX ω, GX ω)) = fun ω i ↦ X a (s i) ω := by
      ext ω i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Function.comp_apply, snocMap, Fin.snoc_last, GX, hut]
      · simp only [Function.comp_apply, snocMap, Fin.snoc_castSucc, FX, s_init]
    have hYeq : (snocMap ∘ fun ω' ↦ (FY ω', GY ω')) = fun ω' i ↦ Y a (s i) ω' := by
      ext ω' i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Function.comp_apply, snocMap, Fin.snoc_last, GY, hut]
      · simp only [Function.comp_apply, snocMap, Fin.snoc_castSucc, FY, s_init]
    rwa [hXeq, hYeq] at hcomp

private lemma identDistrib_of_markov.{u, v}
    {α : Type*} [MeasurableSpace α] {Ω : Type u} {Ω' : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : α → ℝ → Ω → α} {Y : α → ℝ → Ω' → α}
    (hX_meas : ∀ a t, 0 ≤ t → Measurable (X a t))
    (hY_meas : ∀ a t, 0 ≤ t → Measurable (Y a t))
    (hX_ker : ∀ t, 0 < t → ∀ E, MeasurableSet E → Measurable (fun a ↦ μ.real {ω | X a t ω ∈ E}))
    (hX_mkv : ∀ (a : α) (k : ℕ) (s : Fin k → ℝ) (u t : ℝ),
      (∀ i, 0 ≤ s i ∧ s i ≤ u) → 0 ≤ u → 0 < t →
      ∀ A : Set (Fin k → α), MeasurableSet A → ∀ E : Set α, MeasurableSet E →
        μ.real {ω | (fun i ↦ X a (s i) ω) ∈ A ∧ X a (u + t) ω ∈ E} =
          ∫ ω' in {ω | (fun i ↦ X a (s i) ω) ∈ A}, μ.real {ω | X (X a u ω') t ω ∈ E} ∂μ)
    (hY_mkv : ∀ (a : α) (k : ℕ) (s : Fin k → ℝ) (u t : ℝ),
      (∀ i, 0 ≤ s i ∧ s i ≤ u) → 0 ≤ u → 0 < t →
      ∀ A : Set (Fin k → α), MeasurableSet A → ∀ E : Set α, MeasurableSet E →
        μ'.real {ω | (fun i ↦ Y a (s i) ω) ∈ A ∧ Y a (u + t) ω ∈ E} =
          ∫ ω' in {ω | (fun i ↦ Y a (s i) ω) ∈ A}, μ'.real {ω | Y (Y a u ω') t ω ∈ E} ∂μ')
    (h1 : ∀ a t, 0 ≤ t → Measure.map (X a t) μ = Measure.map (Y a t) μ')
    (a : α) (k : ℕ) (t : Fin k → ℝ) (ht : ∀ i, 0 ≤ t i) :
    IdentDistrib (fun ω i ↦ X a (t i) ω) (fun ω' i ↦ Y a (t i) ω') μ μ' := by
  let S : Finset ℝ := Finset.univ.image t
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let s : Fin S.card → ℝ := fun j ↦ (e j).1
  have hs_mono : StrictMono s := fun i j hij ↦ e.strictMono hij
  have hs_nn : ∀ j, 0 ≤ s j := fun j ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e j).2
    dsimp only [s]; exact hi ▸ ht i
  have hstrict := identDistrib_strictMono_of_markov hX_meas hY_meas hX_ker hX_mkv hY_mkv h1
    a S.card s hs_mono hs_nn
  let idx : Fin k → Fin S.card := fun i ↦
    e.symm ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
  have hidx : ∀ i, s (idx i) = t i := fun i ↦ by
    change (e (e.symm ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩)).1 = t i
    simp
  have hcomp := hstrict.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idx i))
  have hXeq : ((fun (z : Fin S.card → α) i ↦ z (idx i)) ∘ fun ω j ↦ X a (s j) ω) =
      fun ω i ↦ X a (t i) ω := by ext ω i; simp only [Function.comp_apply, hidx]
  have hYeq : ((fun (z : Fin S.card → α) i ↦ z (idx i)) ∘ fun ω' j ↦ Y a (s j) ω') =
      fun ω' i ↦ Y a (t i) ω' := by ext ω' i; simp only [Function.comp_apply, hidx]
  rwa [hXeq, hYeq] at hcomp

/-- Multi-time Markov uniqueness: any two processes satisfying `IsKPZFixedPointProcess` with equal
one-time Borel laws have identical $k$-time joint distributions for every $h_0 \in \mathrm{UC}$,
$k \in \mathbb{N}$, and $t : \mathrm{Fin}\,k \to [0, \infty)$. -/
theorem IsKPZFixedPointProcess.identDistrib_of_map_eq.{u, v}
    {τ : TopologicalSpace UCHeight} {Ω : Type u} {Ω' : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    {frakH : UCHeight → ℝ → Ω → UCHeight} {frakH' : UCHeight → ℝ → Ω' → UCHeight}
    (h : IsKPZFixedPointProcess τ μ frakH) (h' : IsKPZFixedPointProcess τ μ' frakH')
    (h1 : ∀ (h₀ : UCHeight) (t : ℝ), 0 ≤ t →
      @Measure.map Ω UCHeight _ (@borel UCHeight τ) (frakH h₀ t) μ =
        @Measure.map Ω' UCHeight _ (@borel UCHeight τ) (frakH' h₀ t) μ')
    (h₀ : UCHeight) (k : ℕ) (t : Fin k → ℝ) (ht : ∀ i, 0 ≤ t i) :
    @IdentDistrib Ω Ω' (Fin k → UCHeight) _ _
      (@MeasurableSpace.pi (Fin k) (fun _ ↦ UCHeight) (fun _ ↦ @borel UCHeight τ))
      (fun ω i ↦ frakH h₀ (t i) ω) (fun ω' i ↦ frakH' h₀ (t i) ω') μ μ' :=
  @identDistrib_of_markov UCHeight (@borel UCHeight τ) Ω Ω' _ _ μ μ'
    h.isProbabilityMeasure h'.isProbabilityMeasure frakH frakH'
    (fun h₁ _ hr ↦ h.measurable_eval h₁ hr) (fun h₁ _ hr ↦ h'.measurable_eval h₁ hr)
    (fun _ hr _ hE ↦ h.measurable_transitionProb hr hE)
    (fun h₁ m r u v hr hu hv _ hA _ hE ↦ h.markov_property h₁ m r u v hr hu hv hA hE)
    (fun h₁ m r u v hr hu hv _ hA _ hE ↦ h'.markov_property h₁ m r u v hr hu hv hA hE)
    h1 h₀ k t ht

end KPZFixedPointScaling

/-! ### 2. Main Theorems -/

section MainTheorems

/-- **Rost–Liggett–Rezakhanlou hydrodynamic limit of TASEP** (Rost 1981, *Z. Wahrsch. Verw.
Gebiete* 58, 41–53; Liggett 1985, *Interacting Particle Systems*; Rezakhanlou 1991, *Comm. Math.
Phys.* 140, 417–448): for every measurable initial density profile $\rho_0 : \mathbb{R} \to [0, 1]$,
there exists a Kruzhkov entropy weak solution $\rho$ of
$\partial_t \rho + \partial_u(\rho(1 - \rho)) = 0$ (unique a.e.\ on $(0, \infty) \times
\mathbb{R}$, equal to `tasepRarefactionDensity` for step initial data $\mathbf{1}_{u \le 0}$),
such that for every family of TASEP processes $(\eta^\varepsilon)_{\varepsilon > 0}$ whose initial
empirical pairings converge in probability to $\int \varphi \rho_0$, the Euler-scaled empirical
pairings at time $t / \varepsilon$ converge in probability to $\int \varphi(u) \rho(t, u)\,du$ for
every $t > 0$ and $\varphi \in C_c(\mathbb{R})$. -/
theorem rost_liggett_tasep_hydrodynamic_limit.{u} :
    ∀ ρ₀ : ℝ → ℝ, Measurable ρ₀ → (∀ u : ℝ, ρ₀ u ∈ Icc (0 : ℝ) 1) →
      ∃ ρ : ℝ → ℝ → ℝ, IsKruzhkovEntropySolution ρ₀ ρ ∧
        (∀ ρ' : ℝ → ℝ → ℝ, IsKruzhkovEntropySolution ρ₀ ρ' →
          ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod volume, ρ' p.1 p.2 = ρ p.1 p.2) ∧
        ((∀ u : ℝ, ρ₀ u = if u ≤ 0 then 1 else 0) →
          ∀ t u : ℝ, 0 < t → ρ t u = tasepRarefactionDensity t u) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (η : ℝ → ℝ → Ω → ℤ → ℕ),
          (∀ ε : ℝ, 0 < ε → IsTASEPProcess μ (η ε)) →
          (∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
            TendstoInMeasure μ (fun ε ω ↦ tasepEmpiricalPairing ε φ (η ε 0 ω))
              (nhdsWithin 0 (Ioi 0)) (fun _ ↦ ∫ u : ℝ, φ u * ρ₀ u)) →
          ∀ t : ℝ, 0 < t → ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
            TendstoInMeasure μ (fun ε ω ↦ tasepEmpiricalPairing ε φ (η ε (t / ε) ω))
              (nhdsWithin 0 (Ioi 0)) (fun _ ↦ ∫ u : ℝ, φ u * ρ t u) := by
  intro ρ₀ hmeas hmem
  refine ⟨burgersHopfLaxDensity ρ₀,
    isKruzhkovEntropySolution_burgersHopfLaxDensity hmeas hmem,
    fun ρ' hρ' ↦ ae_eq_of_isKruzhkovEntropySolution hρ'
      (isKruzhkovEntropySolution_burgersHopfLaxDensity hmeas hmem),
    fun hstep t u ht ↦ burgersHopfLaxDensity_stepInitial hstep ht u,
    fun Ω _ μ η hη hinit t ht φ hφc hφs ↦
      tendstoInMeasure_tasepEmpiricalPairing_burgersHopfLaxDensity hmeas hmem hη hinit ht
        hφc hφs⟩

/-- **Johansson's Tracy–Widom $F_{\mathrm{GUE}}$ fluctuation theorem for exponential LPP**
(Johansson 2000, *Comm. Math. Phys.* 209, 437–476; Tracy–Widom 1994, *Comm. Math. Phys.* 159,
151–174): there exists a Hastings–McLeod Painlevé II solution $q$ whose Tracy–Widom Painlevé
representation `tracyWidomPainleveCdf q` coincides with `tracyWidomGUECdf` everywhere on
$\mathbb{R}$, and for every array of i.i.d.\ $\mathrm{Exp}(1)$ vertex weights $W$, every aspect
ratio $\gamma > 0$, and every $s \in \mathbb{R}$, the rescaled last-passage time
`johanssonNormalizedLPP (W ω) γ N` converges in distribution to `tracyWidomGUECdf s`. -/
theorem johansson_exp_lpp_tracy_widom.{u} :
    ∃ q : ℝ → ℝ, IsTwoSidedHastingsMcLeodSolution q ∧
      (∀ s : ℝ, tracyWidomPainleveCdf q s = tracyWidomGUECdf s) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (W : Ω → ℕ → ℕ → ℝ),
        IsIIDExpOneWeights μ W → ∀ γ : ℝ, 0 < γ → ∀ s : ℝ,
          Tendsto (fun N : ℕ ↦ μ.real {ω | johanssonNormalizedLPP (W ω) γ N ≤ s})
            atTop (nhds (tracyWidomGUECdf s)) :=
  ⟨twQ, isTwoSidedHastingsMcLeodSolution_twQ, tracyWidomPainleveCdf_twQ_eq,
    fun _ _ _ _ hW _ hγ s ↦
      tendsto_johanssonNormalizedLPP_of_meixner (fun _ _ hN hNM ↦ hasMeixnerIdentity hN hNM)
        hW hγ s⟩

end MainTheorems

/-! ### 3. Consequences and Corollaries -/

section RostLiggettCorollaries

/-- Existence and space-time a.e.-uniqueness of Kruzhkov entropy weak solutions for every
measurable initial density $\rho_0 : \mathbb{R} \to [0, 1]$. -/
theorem exists_unique_ae_kruzhkovEntropySolution {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u : ℝ, ρ₀ u ∈ Icc (0 : ℝ) 1) :
    ∃ ρ : ℝ → ℝ → ℝ, IsKruzhkovEntropySolution ρ₀ ρ ∧
      ∀ ρ' : ℝ → ℝ → ℝ, IsKruzhkovEntropySolution ρ₀ ρ' →
        ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod volume, ρ' p.1 p.2 = ρ p.1 p.2 := by
  obtain ⟨ρ, hρ, huniq, _⟩ := rost_liggett_tasep_hydrodynamic_limit.{0} ρ₀ hmeas hmem
  exact ⟨ρ, hρ, huniq⟩

/-- The explicit rarefaction fan `tasepRarefactionDensity` is a Kruzhkov entropy weak solution of
$\partial_t \rho + \partial_u(\rho(1 - \rho)) = 0$ for step initial data $\mathbf{1}_{u \le 0}$.
-/
theorem isKruzhkovEntropySolution_tasepRarefactionDensity :
    IsKruzhkovEntropySolution (fun u : ℝ ↦ if u ≤ 0 then 1 else 0) tasepRarefactionDensity := by
  let ρ₀ : ℝ → ℝ := fun u ↦ if u ≤ 0 then 1 else 0
  have hρ₀_meas : Measurable ρ₀ :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hρ₀_mem : ∀ u : ℝ, ρ₀ u ∈ Icc (0 : ℝ) 1 := fun u ↦ by
    dsimp only [ρ₀]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  obtain ⟨ρ, hρ, _, hraref, _⟩ := rost_liggett_tasep_hydrodynamic_limit.{0} ρ₀ hρ₀_meas hρ₀_mem
  have hpt : ∀ t u : ℝ, 0 < t → ρ t u = tasepRarefactionDensity t u := hraref fun _ ↦ rfl
  have hmeas_un : Measurable (Function.uncurry tasepRarefactionDensity) := by
    have heq : Function.uncurry tasepRarefactionDensity = fun p : ℝ × ℝ ↦
        if 0 < p.1 then min 1 (max 0 ((1 - p.2 / p.1) / 2)) else if p.2 ≤ 0 then 1 else 0 := by
      ext ⟨t, u⟩; exact tasepRarefactionDensity_def t u
    rw [heq]
    refine Measurable.ite (measurable_fst measurableSet_Ioi) ?_
      (Measurable.ite (measurable_snd measurableSet_Iic) measurable_const measurable_const)
    exact measurable_const.min (measurable_const.max
      ((measurable_const.sub (measurable_snd.div measurable_fst)).div_const 2))
  refine (isKruzhkovEntropySolution_iff _ _).mpr
    ⟨hρ₀_meas, hρ₀_mem, hmeas_un, fun t u _ ↦ tasepRarefactionDensity_mem_Icc t u,
      fun u ↦ tasepRarefactionDensity_zero u, fun k hk φ hφd hφs hφnn ↦ ?_⟩
  have hki := ((isKruzhkovEntropySolution_iff _ _).mp hρ).2.2.2.2.2 k hk φ hφd hφs hφnn
  have ht_eq : (∫ u : ℝ, ∫ t in Ioi (0 : ℝ),
        |tasepRarefactionDensity t u - k| * deriv (fun s ↦ φ (s, u)) t) =
      ∫ u : ℝ, ∫ t in Ioi (0 : ℝ), |ρ t u - k| * deriv (fun s ↦ φ (s, u)) t := by
    congr 1; ext u
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hpt t u ht]
  have hu_eq : (∫ t in Ioi (0 : ℝ), ∫ u : ℝ,
        kruzhkovEntropyFlux k (tasepRarefactionDensity t u) * deriv (fun v ↦ φ (t, v)) u) =
      ∫ t in Ioi (0 : ℝ), ∫ u : ℝ,
        kruzhkovEntropyFlux k (ρ t u) * deriv (fun v ↦ φ (t, v)) u :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      congr 1; ext u; rw [hpt t u ht]
  rw [ht_eq, hu_eq]; exact hki

/-- Hydrodynamic rarefaction-fan limit for any family of TASEP processes with macroscopically step
initial data $\rho_0(u) = \mathbf{1}_{u \le 0}$. -/
theorem tendstoInMeasure_tasepEmpiricalPairing_stepInitial_rarefaction.{u} {Ω : Type u}
    [MeasurableSpace Ω] {μ : Measure Ω} {η : ℝ → ℝ → Ω → ℤ → ℕ}
    (hη : ∀ ε : ℝ, 0 < ε → IsTASEPProcess μ (η ε))
    (hinit : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      TendstoInMeasure μ (fun ε ω ↦ tasepEmpiricalPairing ε φ (η ε 0 ω))
        (nhdsWithin 0 (Ioi 0)) (fun _ ↦ ∫ u : ℝ, φ u * (if u ≤ 0 then 1 else 0)))
    {t : ℝ} (ht : 0 < t) {φ : ℝ → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    TendstoInMeasure μ (fun ε ω ↦ tasepEmpiricalPairing ε φ (η ε (t / ε) ω))
      (nhdsWithin 0 (Ioi 0)) (fun _ ↦ ∫ u : ℝ, φ u * tasepRarefactionDensity t u) := by
  let ρ₀ : ℝ → ℝ := fun u ↦ if u ≤ 0 then 1 else 0
  have hρ₀_meas : Measurable ρ₀ :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hρ₀_mem : ∀ u : ℝ, ρ₀ u ∈ Icc (0 : ℝ) 1 := fun u ↦ by
    dsimp only [ρ₀]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  obtain ⟨ρ, _, _, hraref, hlim⟩ := rost_liggett_tasep_hydrodynamic_limit.{u} ρ₀ hρ₀_meas hρ₀_mem
  have hpt : ∀ u : ℝ, ρ t u = tasepRarefactionDensity t u := fun u ↦ hraref (fun _ ↦ rfl) t u ht
  simpa only [hpt] using hlim Ω μ η hη hinit t ht φ hφc hφs

end RostLiggettCorollaries

section TracyWidomAndTASEPCurrentCorollaries

/-- Global continuity of the Tracy–Widom GUE CDF `tracyWidomGUECdf` on $\mathbb{R}$, deduced from
the Hastings–McLeod Painlevé II identity in `johansson_exp_lpp_tracy_widom`. -/
theorem continuous_tracyWidomGUECdf_of_kpz : Continuous tracyWidomGUECdf := by
  obtain ⟨q, hq, heq, _⟩ := johansson_exp_lpp_tracy_widom.{0}
  simpa only [funext heq] using hq.continuous_tracyWidomPainleveCdf

/-- Global continuity of the Airy kernel Fredholm determinant CDF
$s \mapsto \det(I - K_{\mathrm{Airy}})_{L^2(s, \infty)}$ on $\mathbb{R}$. -/
theorem continuous_fredholmDet_airyKernel :
    Continuous (fun s : ℝ ↦
      fredholmDet (volume.restrict (Ioi s)) (fun u v : ℝ ↦ (airyKernel (u : ℂ) (v : ℂ)).re)) := by
  simpa only [funext fredholmDet_airyKernel_eq_tracyWidomGUECdf] using
    continuous_tracyWidomGUECdf_of_kpz

/-- Strict positivity $0 < F_{\mathrm{GUE}}(s)$ of the Tracy–Widom GUE CDF for all
$s \in \mathbb{R}$, deduced from the Painlevé II exponential representation. -/
theorem tracyWidomGUECdf_pos_of_kpz (s : ℝ) : 0 < tracyWidomGUECdf s := by
  obtain ⟨q, _, heq, _⟩ := johansson_exp_lpp_tracy_widom.{0}
  rw [← heq s]; exact tracyWidomPainleveCdf_pos q s

/-- Diagonal ($\gamma = 1$) Johansson Tracy–Widom GUE fluctuation theorem:
$(L(N, N) - 4 N) / (2^{4/3} N^{1/3})$ converges in distribution to `tracyWidomGUECdf`. -/
theorem tendsto_diag_directedLastPassageTime_tracyWidomGUE.{u} {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : Ω → ℕ → ℕ → ℝ} (hW : IsIIDExpOneWeights μ W) (s : ℝ) :
    Tendsto (fun N : ℕ ↦ μ.real {ω | (directedLastPassageTime (W ω) N N - 4 * (N : ℝ)) /
      (2 ^ (4 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) ≤ s})
      atTop (nhds (tracyWidomGUECdf s)) := by
  obtain ⟨_, _, _, hlim⟩ := johansson_exp_lpp_tracy_widom.{u}
  have h1 := hlim Ω μ W hW 1 zero_lt_one s
  refine h1.congr fun N ↦ ?_
  simp only [johanssonNormalizedLPP_one]

/-- Diagonal ($\gamma = 1$) Johansson fluctuation theorem in Airy Fredholm determinant form. -/
theorem tendsto_diag_directedLastPassageTime_fredholmDet.{u} {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : Ω → ℕ → ℕ → ℝ} (hW : IsIIDExpOneWeights μ W) (s : ℝ) :
    Tendsto (fun N : ℕ ↦ μ.real {ω | (directedLastPassageTime (W ω) N N - 4 * (N : ℝ)) /
      (2 ^ (4 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) ≤ s})
      atTop (nhds (fredholmDet (volume.restrict (Ioi s))
        (fun u v : ℝ ↦ (airyKernel (u : ℂ) (v : ℂ)).re))) := by
  rw [fredholmDet_airyKernel_eq_tracyWidomGUECdf]
  exact tendsto_diag_directedLastPassageTime_tracyWidomGUE hW s

/-- **Exact asymptotic Tracy–Widom $F_{\mathrm{GUE}}$ fluctuation law for the coupled TASEP origin
current** `tasepCoupledCurrent`: $(\frac{1}{4} t - J_t) / (2^{-4/3} t^{1/3}) \Rightarrow
F_{\mathrm{GUE}}$ as $t \to \infty$. -/
theorem tendsto_tasepCoupledCurrent_tracyWidomGUE.{u} {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : Ω → ℕ → ℕ → ℝ} (hW : IsIIDExpOneWeights μ W) (s : ℝ) :
    Tendsto (fun t : ℝ ↦ μ.real
      {ω | ((1 / 4 : ℝ) * t - (tasepCoupledCurrent (W ω) t : ℝ)) /
        (2 ^ (-(4 / 3 : ℝ)) * t ^ (1 / 3 : ℝ)) ≤ s})
      atTop (nhds (tracyWidomGUECdf s)) := by
  let u : ℝ → ℝ := fun t ↦ t / 4 - s * 2 ^ (-(4 / 3 : ℝ)) * t ^ (1 / 3 : ℝ)
  let N_t : ℝ → ℕ := fun t ↦ ⌈u t⌉₊
  let s_t : ℝ → ℝ := fun t ↦
    (t - 4 * (N_t t : ℝ)) / (2 ^ (4 / 3 : ℝ) * (N_t t : ℝ) ^ (1 / 3 : ℝ))
  have hs_lim : Tendsto s_t atTop (nhds s) := tendsto_tasepCurrentThreshold_atTop s
  have hu_div : Tendsto (fun t : ℝ ↦ u t / t) atTop (nhds (1 / 4)) := by
    have h1 := (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul
        (s * 2 ^ (-(4 / 3 : ℝ))))
    rw [mul_zero, sub_zero] at h1; refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hrp : t ^ (1 / 3 : ℝ) / t = t ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_sub_one ht.ne']; norm_num
    dsimp only [u]; rw [sub_div, mul_div_assoc, hrp]; field_simp [ht.ne']
  have hu_atTop : Tendsto u atTop atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [hu_div.eventually (Ioi_mem_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4)),
      eventually_gt_atTop (max (8 * B) 1)] with t ht1 htB
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans htB.le)
    have h8 : t / 8 < u t := by have := (lt_div_iff₀ ht0).mp ht1; linarith
    have hB : 8 * B < t := lt_of_le_of_lt (le_max_left _ _) htB
    linarith
  have hN_atTop : Tendsto N_t atTop atTop := tendsto_atTop.mpr fun m ↦ by
    filter_upwards [hu_atTop.eventually (eventually_ge_atTop (m : ℝ))] with t ht
    exact le_trans (by simp) (Nat.ceil_mono ht)
  have hev_eq : ∀ᶠ t : ℝ in atTop,
      μ.real {ω | ((1 / 4 : ℝ) * t - (tasepCoupledCurrent (W ω) t : ℝ)) /
        (2 ^ (-(4 / 3 : ℝ)) * t ^ (1 / 3 : ℝ)) ≤ s} =
      μ.real {ω | (directedLastPassageTime (W ω) (N_t t) (N_t t) - 4 * (N_t t : ℝ)) /
        (2 ^ (4 / 3 : ℝ) * (N_t t : ℝ) ^ (1 / 3 : ℝ)) ≤ s_t t} := by
    filter_upwards [hu_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      eventually_gt_atTop (0 : ℝ)] with t hu0 ht0
    have hN1 : 1 ≤ N_t t := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hu0)
    have hsc : 0 < 2 ^ (-(4 / 3 : ℝ)) * t ^ (1 / 3 : ℝ) := by positivity
    have hset1 : {ω | ((1 / 4 : ℝ) * t - (tasepCoupledCurrent (W ω) t : ℝ)) /
        (2 ^ (-(4 / 3 : ℝ)) * t ^ (1 / 3 : ℝ)) ≤ s} =
        {ω | N_t t ≤ tasepCoupledCurrent (W ω) t} := by
      ext ω; simp only [mem_ofPred, div_le_iff₀ hsc]
      exact ⟨fun hle ↦ Nat.ceil_le.mpr (by dsimp only [u]; linarith),
        fun hge ↦ by have := Nat.ceil_le.mp hge; dsimp only [u] at this; linarith⟩
    have hden_pos : 0 < 2 ^ (4 / 3 : ℝ) * (N_t t : ℝ) ^ (1 / 3 : ℝ) := by
      have : (0 : ℝ) < N_t t := by exact_mod_cast hN1
      positivity
    have hset2 : {ω | directedLastPassageTime (W ω) (N_t t) (N_t t) ≤ t} =
        {ω | (directedLastPassageTime (W ω) (N_t t) (N_t t) - 4 * (N_t t : ℝ)) /
          (2 ^ (4 / 3 : ℝ) * (N_t t : ℝ) ^ (1 / 3 : ℝ)) ≤ s_t t} := by
      ext ω; simp only [mem_ofPred, s_t, div_le_div_iff_of_pos_right hden_pos]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset1, hW.measureReal_le_tasepCoupledCurrent_eq t hN1, hset2]
  have _ : IsProbabilityMeasure μ := ((isIIDExpOneWeights_iff μ W).mp hW).1
  have hFc : Continuous tracyWidomGUECdf := continuous_tracyWidomGUECdf_of_kpz
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hsub_c : ContinuousAt (fun x : ℝ ↦ tracyWidomGUECdf (s - x)) 0 :=
      (hFc.comp (continuous_const.sub continuous_id)).continuousAt
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hsub_c.eventually (Ioi_mem_nhds (by simpa using ha)))
    have ha_lt : a < tracyWidomGUECdf (s - δ / 2) := hδ (y := δ / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ0)]; linarith)
    filter_upwards [hev_eq, hs_lim.eventually (Ioi_mem_nhds (by linarith : s - δ / 2 < s)),
      ((tendsto_diag_directedLastPassageTime_tracyWidomGUE hW (s - δ / 2)).comp hN_atTop).eventually
        (Ioi_mem_nhds ha_lt)] with t heq hst hlow
    rw [heq]; exact lt_of_lt_of_le hlow
      (measureReal_mono (fun ω hω ↦ le_trans hω hst.le) (measure_ne_top μ _))
  · have hadd_c : ContinuousAt (fun x : ℝ ↦ tracyWidomGUECdf (s + x)) 0 :=
      (hFc.comp (continuous_const.add continuous_id)).continuousAt
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hadd_c.eventually (Iio_mem_nhds (by simpa using hb)))
    have hb_gt : tracyWidomGUECdf (s + δ / 2) < b := hδ (y := δ / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ0)]; linarith)
    filter_upwards [hev_eq, hs_lim.eventually (Iio_mem_nhds (by linarith : s < s + δ / 2)),
      ((tendsto_diag_directedLastPassageTime_tracyWidomGUE hW (s + δ / 2)).comp hN_atTop).eventually
        (Iio_mem_nhds hb_gt)] with t heq hst hhigh
    rw [heq]; exact lt_of_le_of_lt
      (measureReal_mono (fun ω hω ↦ le_trans hω hst.le) (measure_ne_top μ _)) hhigh

/-- Exact Airy Fredholm determinant fluctuation law for `tasepCoupledCurrent`. -/
theorem tendsto_tasepCoupledCurrent_fredholmDet_airyKernel.{u} {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : Ω → ℕ → ℕ → ℝ} (hW : IsIIDExpOneWeights μ W) (s : ℝ) :
    Tendsto (fun t : ℝ ↦ μ.real
      {ω | ((1 / 4 : ℝ) * t - (tasepCoupledCurrent (W ω) t : ℝ)) /
        (2 ^ (-(4 / 3 : ℝ)) * t ^ (1 / 3 : ℝ)) ≤ s})
      atTop (nhds (fredholmDet (volume.restrict (Ioi s))
        (fun u v : ℝ ↦ (airyKernel (u : ℂ) (v : ℂ)).re))) := by
  rw [fredholmDet_airyKernel_eq_tracyWidomGUECdf]
  exact tendsto_tasepCoupledCurrent_tracyWidomGUE hW s

end TracyWidomAndTASEPCurrentCorollaries

end PaperLib.ProbabilityTheory
