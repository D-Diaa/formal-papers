module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Expansion
public import PaperLib.Analysis.DyadicSquareFunction.Martingale
public import PaperLib.Probability.Martingale.Transform.LowerBdg

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# One-Dimensional Dyadic Square-Function $L^p$ Inequality ($1 < p < \infty$)

This module establishes the unweighted $L^p([0, 1))$ inequality ($1 < p < \infty$) for the
one-dimensional centered dyadic square function `MeasureTheory.dyadicSquareFunction1D` on
`MeasureTheory.unitIntervalIco` equipped with restricted Lebesgue probability measure
`volume.restrict unitIntervalIco`, together with its bridge to 1D Haar wavelet expansions and
concrete benchmarks:

1. Conditional expectation $L^p$ contraction for the centered dyadic martingale
   $f_N - f_0$ (`MeasureTheory.integral_abs_dyadicMartingale1D_sub_zero_rpow_le`).
2. Monotone convergence and discrete lower Burkholder--Davis--Gundy bounds for the extended and
   real-valued dyadic square functions
   (`MeasureTheory.lintegral_eDyadicSquareFunction1D_unitIntervalIco_rpow_le`,
   `MeasureTheory.memLp_dyadicSquareFunction1D_unitIntervalIco`,
   `MeasureTheory.integral_dyadicSquareFunction1D_unitIntervalIco_rpow_le`,
   `MeasureTheory.integral_dyadicSquareFunction1D_unitIntervalIco_rpow_le_two_mul`, and
   `MeasureTheory.eLpNorm_dyadicSquareFunction1D_unitIntervalIco_le`).
3. Exact identification of dyadic martingale differences with 1D Haar wavelet terms
   (`MeasureTheory.dyadicDiff1D_dyadicInterval1D_eq_haarCoeff1D`) and the resulting $L^p$ bound
   for partial Haar square functions (`MeasureTheory.integral_haarSquareFun1DPartial_rpow_le`).
4. Concrete witnesses on $[0, 1)$ via the fundamental Haar wavelet `haar1D 1 0` and the unit
   constant function (`MeasureTheory.exists_nontrivial_dyadicSquareFunction1D_lp` and
   `MeasureTheory.exists_const_dyadicSquareFunction1D_zero_of_norm_one`).

## Main declarations

* `MeasureTheory.integral_abs_dyadicMartingale1D_sub_zero_rpow_le`
* `MeasureTheory.lintegral_eDyadicSquareFunction1D_unitIntervalIco_rpow_le`
* `MeasureTheory.memLp_dyadicSquareFunction1D_unitIntervalIco`
* `MeasureTheory.integral_dyadicSquareFunction1D_unitIntervalIco_rpow_le`
* `MeasureTheory.integral_dyadicSquareFunction1D_unitIntervalIco_rpow_le_two_mul`
* `MeasureTheory.eLpNorm_dyadicSquareFunction1D_unitIntervalIco_le`
* `MeasureTheory.dyadicDiff1D_dyadicInterval1D_eq_haarCoeff1D`
* `MeasureTheory.integral_haarSquareFun1DPartial_rpow_le`
* `MeasureTheory.exists_nontrivial_dyadicSquareFunction1D_lp`
* `MeasureTheory.exists_const_dyadicSquareFunction1D_zero_of_norm_one`
-/

public section

open Filter MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace MeasureTheory

/-! ### 1. Centered Dyadic Martingale Contraction and Square-Function $L^p$ Bounds -/

section SquareFunctionLp

private lemma dyadicMartingale1D_sub_zero_eq_of_mem {g : ℝ → ℝ}
    (hg : IntegrableOn g unitIntervalIco volume) (N : ℕ) {x : ℝ}
    (hx : x ∈ unitIntervalIco) :
    dyadicMartingale1D g N x - dyadicMartingale1D g 0 x =
      dyadicMartingale1D (fun t ↦ g t - ∫ s in unitIntervalIco, g s) N x := by
  set c : ℝ := ∫ s in unitIntervalIco, g s
  set I : Set ℝ := dyadicInterval1D (N : ℤ) (unitDyadicIdx N x : ℤ)
  have hI_gen : I ∈ dyadicGen1D N :=
    mem_dyadicGen1D_iff.mpr ⟨unitDyadicIdx N x, unitDyadicIdx_lt_two_pow hx, rfl⟩
  have hxI : x ∈ I := mem_dyadicInterval1D_unitDyadicIdx hx
  have hI_sub : I ⊆ unitIntervalIco :=
    dyadicInterval1D_subset_Ico (Int.natCast_nonneg _)
      (by exact_mod_cast unitDyadicIdx_lt_two_pow hx)
  have hgI : IntegrableOn g I volume := hg.mono_set hI_sub
  have hcI : IntegrableOn (fun _ : ℝ ↦ c) I volume :=
    integrableOn_const (hs := by rw [volume_dyadicInterval1D]; exact ENNReal.ofReal_ne_top)
  have hvol0 : volume.real I ≠ 0 := by
    rw [volume_real_dyadicInterval1D]
    exact zpow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [dyadicMartingale1D_of_mem hI_gen hxI, dyadicMartingale1D_zero_of_mem hx,
    dyadicMartingale1D_of_mem hI_gen hxI]
  simp only [setAverage_eq, smul_eq_mul]
  rw [integral_sub hgI hcI, setIntegral_const, smul_eq_mul, mul_sub,
    ← mul_assoc, inv_mul_cancel₀ hvol0, one_mul]

/-- $L^p([0, 1))$ contraction ($1 \le p < \infty$) for the zero-mean dyadic martingale
$f_N - f_0$. -/
theorem integral_abs_dyadicMartingale1D_sub_zero_rpow_le
    {g : ℝ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict unitIntervalIco)) (N : ℕ) :
    ∫ x in unitIntervalIco, |dyadicMartingale1D g N x - dyadicMartingale1D g 0 x| ^ p ≤
      ∫ x in unitIntervalIco, |g x - ∫ t in unitIntervalIco, g t| ^ p := by
  let μ : Measure ℝ := volume.restrict unitIntervalIco
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hg_int : IntegrableOn g unitIntervalIco volume := hg.integrable hp1
  set c : ℝ := ∫ t in unitIntervalIco, g t
  let g₀ : ℝ → ℝ := fun t ↦ g t - c
  have hg₀ : MemLp g₀ (ENNReal.ofReal p) μ :=
    hg.sub (memLp_const c)
  have hg₀_int : IntegrableOn g₀ unitIntervalIco volume := hg₀.integrable hp1
  have hg₀_rpow : Integrable (fun x ↦ ‖g₀ x‖ ^ p) μ := by
    have h1 := hg₀.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h1
  have hcond_rpow :
      (fun x ↦ ‖μ[g₀ | dyadicFiltration1D N] x‖ ^ p) ≤ᵐ[μ]
        μ[(fun x ↦ ‖g₀ x‖ ^ p) | dyadicFiltration1D N] :=
    Integrable.norm_condExp_rpow_le hp hg₀_rpow
  have hcond_mem : MemLp (μ[g₀ | dyadicFiltration1D N]) (ENNReal.ofReal p) μ :=
    hg₀.condExp hp1
  have hcond_int : Integrable (fun x ↦ ‖μ[g₀ | dyadicFiltration1D N] x‖ ^ p) μ := by
    have h1 := hcond_mem.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h1
  have hint_le :
      ∫ x, ‖μ[g₀ | dyadicFiltration1D N] x‖ ^ p ∂μ ≤ ∫ x, ‖g₀ x‖ ^ p ∂μ := by
    refine (integral_mono_ae hcond_int integrable_condExp hcond_rpow).trans_eq ?_
    exact integral_condExp (dyadicFiltration1D.le N)
  have hae_eq :
      (fun x ↦ dyadicMartingale1D g N x - dyadicMartingale1D g 0 x) =ᵐ[μ]
        μ[g₀ | dyadicFiltration1D N] := by
    have hae1 : (fun x ↦ dyadicMartingale1D g N x - dyadicMartingale1D g 0 x) =ᵐ[μ]
        dyadicMartingale1D g₀ N :=
      ae_restrict_of_forall_mem measurableSet_unitIntervalIco
        fun _ hx ↦ dyadicMartingale1D_sub_zero_eq_of_mem hg_int N hx
    exact hae1.trans (dyadicMartingale1D_ae_eq_condExp hg₀_int N)
  have hint_congr :
      ∫ x in unitIntervalIco, |dyadicMartingale1D g N x - dyadicMartingale1D g 0 x| ^ p =
        ∫ x, ‖μ[g₀ | dyadicFiltration1D N] x‖ ^ p ∂μ :=
    integral_congr_ae (hae_eq.mono fun x hx ↦ by simp only [Real.norm_eq_abs, hx])
  rw [hint_congr]
  simpa only [Real.norm_eq_abs, g₀] using hint_le

private lemma iSup_rpow_ennreal (u : ℕ → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    (⨆ N : ℕ, u N) ^ q = ⨆ N : ℕ, u N ^ q := by
  refine le_antisymm ?_ (iSup_le fun N ↦ ENNReal.rpow_le_rpow (le_iSup u N) hq.le)
  have hle : (⨆ N : ℕ, u N) ≤ (⨆ M : ℕ, u M ^ q) ^ (1 / q) := iSup_le fun N ↦
    calc u N = (u N ^ q) ^ (1 / q) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
      _ ≤ (⨆ M : ℕ, u M ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow (le_iSup (fun M ↦ u M ^ q) N) (one_div_nonneg.mpr hq.le)
  calc (⨆ N : ℕ, u N) ^ q
      ≤ ((⨆ M : ℕ, u M ^ q) ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow hle hq.le
    _ = ⨆ M : ℕ, u M ^ q := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

private lemma partial_sum_inc_sq_eq_quadraticVariation (g : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    (∑ n ∈ Finset.range N,
        ENNReal.ofReal ((dyadicMartingale1D g (n + 1) x - dyadicMartingale1D g n x) ^ 2)) =
      ENNReal.ofReal (quadraticVariation (dyadicMartingale1D g) N x) := by
  rw [quadraticVariation_def, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma one_le_ofReal_of_one_lt {p : ℝ} (hp : 1 < p) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le

/-- Extended-real $L^p([0, 1))$ inequality ($1 < p < \infty$) for
`eDyadicSquareFunction1D unitIntervalIco g`. -/
theorem lintegral_eDyadicSquareFunction1D_unitIntervalIco_rpow_le
    {g : ℝ → ℝ} {p : ℝ} (hp : 1 < p)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict unitIntervalIco)) :
    ∫⁻ x in unitIntervalIco, eDyadicSquareFunction1D unitIntervalIco g x ^ p ≤
      ENNReal.ofReal (martingaleBdgLowerConst p ^ p *
        ∫ x in unitIntervalIco, |g x - ∫ t in unitIntervalIco, g t| ^ p) := by
  let μ : Measure ℝ := volume.restrict unitIntervalIco
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := one_le_ofReal_of_one_lt hp
  have hg_int : IntegrableOn g unitIntervalIco volume := hg.integrable hp1
  have hM : Martingale (dyadicMartingale1D g) dyadicFiltration1D
      (volume.restrict unitIntervalIco) :=
    martingale_dyadicMartingale1D hg_int
  have hpoint : ∀ x : ℝ,
      eDyadicSquareFunction1D unitIntervalIco g x ^ p =
        ⨆ N : ℕ,
          ENNReal.ofReal (quadraticVariation (dyadicMartingale1D g) N x) ^ (p / 2) := by
    intro x
    calc eDyadicSquareFunction1D unitIntervalIco g x ^ p
        = (eDyadicSquareFunction1D unitIntervalIco g x ^ (2 : ℝ)) ^ (p / 2) := by
          rw [← ENNReal.rpow_mul]; ring_nf
      _ = (∑' n : ℕ,
            ENNReal.ofReal ((dyadicMartingale1D g (n + 1) x - dyadicMartingale1D g n x) ^ 2)) ^
            (p / 2) := by
          rw [eDyadicSquareFunction1D_unitIntervalIco_sq_eq]
      _ = (⨆ N : ℕ, ∑ n ∈ Finset.range N,
            ENNReal.ofReal ((dyadicMartingale1D g (n + 1) x - dyadicMartingale1D g n x) ^ 2)) ^
            (p / 2) := by
          rw [ENNReal.tsum_eq_iSup_nat]
      _ = (⨆ N : ℕ, ENNReal.ofReal (quadraticVariation (dyadicMartingale1D g) N x)) ^
            (p / 2) := by
          simp_rw [partial_sum_inc_sq_eq_quadraticVariation]
      _ = ⨆ N : ℕ,
            ENNReal.ofReal (quadraticVariation (dyadicMartingale1D g) N x) ^ (p / 2) :=
          iSup_rpow_ennreal _ (by positivity)
  have hmeas : ∀ N : ℕ, Measurable
      (fun x ↦ ENNReal.ofReal (quadraticVariation (dyadicMartingale1D g) N x) ^ (p / 2)) :=
    fun N ↦
      (((hM.stronglyAdapted.quadraticVariation N).mono
        (dyadicFiltration1D.le N)).measurable.ennreal_ofReal).pow_const (p / 2)
  have hmono : Monotone
      (fun N x ↦ ENNReal.ofReal (quadraticVariation (dyadicMartingale1D g) N x) ^ (p / 2)) :=
    fun _ _ hmn x ↦ ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (monotone_quadraticVariation (dyadicMartingale1D g) x hmn))
      (by positivity)
  simp_rw [hpoint]
  rw [lintegral_iSup hmeas hmono]
  refine iSup_le fun N ↦ ?_
  have hMN : MemLp (dyadicMartingale1D g N) (ENNReal.ofReal p) μ :=
    (hg.condExp hp1).ae_eq (dyadicMartingale1D_ae_eq_condExp hg_int N).symm
  have hqv_mem : MemLp (fun x ↦ √(quadraticVariation (dyadicMartingale1D g) N x))
      (ENNReal.ofReal p) μ :=
    hM.memLp_sqrt_quadraticVariation hp N hMN
  have hqv_int :
      Integrable (fun x ↦ quadraticVariation (dyadicMartingale1D g) N x ^ (p / 2)) μ := by
    have h1 := hqv_mem.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    refine h1.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (quadraticVariation_nonneg _ _ _), one_div_mul_eq_div]
  have hlin_eq :
      (∫⁻ x, ENNReal.ofReal (quadraticVariation (dyadicMartingale1D g) N x) ^ (p / 2) ∂μ) =
        ENNReal.ofReal (∫ x, quadraticVariation (dyadicMartingale1D g) N x ^ (p / 2) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hqv_int
      (.of_forall fun x ↦ Real.rpow_nonneg (quadraticVariation_nonneg _ _ _) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (quadraticVariation_nonneg _ _ _) (by positivity)]
  rw [hlin_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ x in unitIntervalIco, quadraticVariation (dyadicMartingale1D g) N x ^ (p / 2)
      ≤ martingaleBdgLowerConst p ^ p *
          ∫ x in unitIntervalIco, |dyadicMartingale1D g N x - dyadicMartingale1D g 0 x| ^ p :=
        hM.integral_quadraticVariation_rpow_half_le hp N hMN
    _ ≤ martingaleBdgLowerConst p ^ p *
          ∫ x in unitIntervalIco, |g x - ∫ t in unitIntervalIco, g t| ^ p :=
        mul_le_mul_of_nonneg_left (integral_abs_dyadicMartingale1D_sub_zero_rpow_le hp.le hg N)
          (Real.rpow_nonneg (martingaleBdgLowerConst_pos hp).le p)

/-- If $g \in L^p([0, 1))$ for $1 < p < \infty$, then `dyadicSquareFunction1D unitIntervalIco g`
belongs to $L^p([0, 1))$. -/
theorem memLp_dyadicSquareFunction1D_unitIntervalIco
    {g : ℝ → ℝ} {p : ℝ} (hp : 1 < p)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict unitIntervalIco)) :
    MemLp (dyadicSquareFunction1D unitIntervalIco g) (ENNReal.ofReal p)
      (volume.restrict unitIntervalIco) := by
  let μ : Measure ℝ := volume.restrict unitIntervalIco
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hmeas : AEStronglyMeasurable (dyadicSquareFunction1D unitIntervalIco g) μ :=
    (measurable_dyadicSquareFunction1D unitIntervalIco g).aestronglyMeasurable
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hp0.le]
  have hlin_le :
      (∫⁻ x, ‖dyadicSquareFunction1D unitIntervalIco g x‖ₑ ^ p ∂μ) ≤
        ∫⁻ x, eDyadicSquareFunction1D unitIntervalIco g x ^ p ∂μ := by
    refine lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hp0.le
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (dyadicSquareFunction1D_nonneg _ _ _),
      dyadicSquareFunction1D_def]
    exact ENNReal.ofReal_toReal_le
  have hlin_lt : (∫⁻ x, ‖dyadicSquareFunction1D unitIntervalIco g x‖ₑ ^ p ∂μ) < ⊤ :=
    (hlin_le.trans (lintegral_eDyadicSquareFunction1D_unitIntervalIco_rpow_le hp hg)).trans_lt
      ENNReal.ofReal_lt_top
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) hlin_lt.ne

/-- Mean-subtracted $L^p([0, 1))$ inequality ($1 < p < \infty$) for
`dyadicSquareFunction1D unitIntervalIco g`. -/
theorem integral_dyadicSquareFunction1D_unitIntervalIco_rpow_le
    {g : ℝ → ℝ} {p : ℝ} (hp : 1 < p)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict unitIntervalIco)) :
    ∫ x in unitIntervalIco, dyadicSquareFunction1D unitIntervalIco g x ^ p ≤
      martingaleBdgLowerConst p ^ p *
        ∫ x in unitIntervalIco, |g x - ∫ t in unitIntervalIco, g t| ^ p := by
  let μ : Measure ℝ := volume.restrict unitIntervalIco
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hmem := memLp_dyadicSquareFunction1D_unitIntervalIco hp hg
  have hint : Integrable (fun x ↦ dyadicSquareFunction1D unitIntervalIco g x ^ p) μ := by
    have h1 := hmem.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    refine h1.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (dyadicSquareFunction1D_nonneg _ _ _)]
  have hrhs_nn : 0 ≤ martingaleBdgLowerConst p ^ p *
      ∫ x in unitIntervalIco, |g x - ∫ t in unitIntervalIco, g t| ^ p :=
    mul_nonneg (Real.rpow_nonneg (martingaleBdgLowerConst_pos hp).le p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
    ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun x ↦ Real.rpow_nonneg (dyadicSquareFunction1D_nonneg _ _ _) p)]
  refine (lintegral_mono fun x ↦ ?_).trans
    (lintegral_eDyadicSquareFunction1D_unitIntervalIco_rpow_le hp hg)
  rw [← ENNReal.ofReal_rpow_of_nonneg (dyadicSquareFunction1D_nonneg _ _ _) hp0.le,
    dyadicSquareFunction1D_def]
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0.le

private lemma integral_abs_sub_integral_rpow_le
    {g : ℝ → ℝ} {p : ℝ} (hp : 1 < p)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict unitIntervalIco)) :
    ∫ x in unitIntervalIco, |g x - ∫ t in unitIntervalIco, g t| ^ p ≤
      (2 : ℝ) ^ p * ∫ x in unitIntervalIco, |g x| ^ p := by
  let μ : Measure ℝ := volume.restrict unitIntervalIco
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := one_le_ofReal_of_one_lt hp
  set c : ℝ := ∫ t in unitIntervalIco, g t
  have hc_le : ENNReal.ofReal |c| ≤ eLpNorm g (ENNReal.ofReal p) μ := by
    have hnorm : |c| ≤ ∫ t, |g t| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g
    have h1 : ENNReal.ofReal (∫ t, |g t| ∂μ) = eLpNorm g 1 μ := by
      simp only [← Real.norm_eq_abs]
      rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal (hg.integrable hp1).norm
          (.of_forall fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun x ↦ by rw [ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hnorm).trans
      (h1.trans_le (eLpNorm_le_eLpNorm_of_exponent_le hp1))
  have hconst_eq : eLpNorm (fun _ : ℝ ↦ c) (ENNReal.ofReal p) μ = ENNReal.ofReal |c| := by
    rw [eLpNorm_const' c hp_ne0 ENNReal.ofReal_ne_top, measure_univ, ENNReal.one_rpow,
      mul_one, Real.eNorm_eq_ofReal_abs]
  have hsub_le : eLpNorm (fun x ↦ g x - c) (ENNReal.ofReal p) μ ≤
      2 * eLpNorm g (ENNReal.ofReal p) μ := by
    calc eLpNorm (fun x ↦ g x - c) (ENNReal.ofReal p) μ
        ≤ eLpNorm g (ENNReal.ofReal p) μ + eLpNorm (fun _ : ℝ ↦ c) (ENNReal.ofReal p) μ :=
          eLpNorm_sub_le hp1
      _ = eLpNorm g (ENNReal.ofReal p) μ + ENNReal.ofReal |c| := by rw [hconst_eq]
      _ ≤ eLpNorm g (ENNReal.ofReal p) μ + eLpNorm g (ENNReal.ofReal p) μ :=
          add_le_add le_rfl hc_le
      _ = 2 * eLpNorm g (ENNReal.ofReal p) μ := (two_mul _).symm
  have hpow_le : eLpNorm (fun x ↦ g x - c) (ENNReal.ofReal p) μ ^ p ≤
      (2 * eLpNorm g (ENNReal.ofReal p) μ) ^ p :=
    ENNReal.rpow_le_rpow hsub_le hp0.le
  have hg_sub : MemLp (fun x ↦ g x - c) (ENNReal.ofReal p) μ := hg.sub (memLp_const c)
  have h_eq : ∀ {f : ℝ → ℝ}, MemLp f (ENNReal.ofReal p) μ →
      eLpNorm f (ENNReal.ofReal p) μ ^ p = ENNReal.ofReal (∫ x, |f x| ^ p ∂μ) := fun {f} hf ↦ by
    have hint_nn : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    rw [hf.eLpNorm_eq_integral_rpow_norm hp_ne0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ← one_div,
      ← ENNReal.ofReal_rpow_of_nonneg hint_nn (one_div_nonneg.mpr hp0.le),
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    simp only [Real.norm_eq_abs]
  rw [h_eq hg_sub, ENNReal.mul_rpow_of_nonneg 2 (eLpNorm g (ENNReal.ofReal p) μ) hp0.le,
    h_eq hg, show (2 : ℝ≥0∞) ^ p = ENNReal.ofReal ((2 : ℝ) ^ p) by
      rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two hp0.le]; norm_num,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two p)] at hpow_le
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg zero_le_two p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))).mp hpow_le

/-- Uncentered $L^p([0, 1))$ inequality ($1 < p < \infty$) for
`dyadicSquareFunction1D unitIntervalIco g` with constant $(2 B_p)^p$. -/
theorem integral_dyadicSquareFunction1D_unitIntervalIco_rpow_le_two_mul
    {g : ℝ → ℝ} {p : ℝ} (hp : 1 < p)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict unitIntervalIco)) :
    ∫ x in unitIntervalIco, dyadicSquareFunction1D unitIntervalIco g x ^ p ≤
      (2 * martingaleBdgLowerConst p) ^ p * ∫ x in unitIntervalIco, |g x| ^ p := by
  have hB_nn : 0 ≤ martingaleBdgLowerConst p := (martingaleBdgLowerConst_pos hp).le
  calc ∫ x in unitIntervalIco, dyadicSquareFunction1D unitIntervalIco g x ^ p
      ≤ martingaleBdgLowerConst p ^ p *
          ∫ x in unitIntervalIco, |g x - ∫ t in unitIntervalIco, g t| ^ p :=
        integral_dyadicSquareFunction1D_unitIntervalIco_rpow_le hp hg
    _ ≤ martingaleBdgLowerConst p ^ p *
          ((2 : ℝ) ^ p * ∫ x in unitIntervalIco, |g x| ^ p) :=
        mul_le_mul_of_nonneg_left (integral_abs_sub_integral_rpow_le hp hg)
          (Real.rpow_nonneg hB_nn p)
    _ = (2 * martingaleBdgLowerConst p) ^ p * ∫ x in unitIntervalIco, |g x| ^ p := by
        rw [Real.mul_rpow zero_le_two hB_nn]; ring

/-- Extended `eLpNorm` bound ($1 < p < \infty$) for
`dyadicSquareFunction1D unitIntervalIco g`:
$\|S_{[0, 1)} g\|_{L^p([0, 1))} \le 2 B_p \|g\|_{L^p([0, 1))}$. -/
theorem eLpNorm_dyadicSquareFunction1D_unitIntervalIco_le
    (g : ℝ → ℝ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (dyadicSquareFunction1D unitIntervalIco g) (ENNReal.ofReal p)
        (volume.restrict unitIntervalIco) ≤
      ENNReal.ofReal (2 * martingaleBdgLowerConst p) *
        eLpNorm g (ENNReal.ofReal p) (volume.restrict unitIntervalIco) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have h2B_pos : 0 < 2 * martingaleBdgLowerConst p :=
    mul_pos two_pos (martingaleBdgLowerConst_pos hp)
  rcases eq_top_or_lt_top
      (eLpNorm g (ENNReal.ofReal p) (volume.restrict unitIntervalIco)) with htop | hlt
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h2B_pos).ne']
    exact le_top
  · have hg : MemLp g (ENNReal.ofReal p) (volume.restrict unitIntervalIco) := hlt
    have hsf := memLp_dyadicSquareFunction1D_unitIntervalIco hp hg
    have hsf_nn : 0 ≤ ∫ x in unitIntervalIco, ‖dyadicSquareFunction1D unitIntervalIco g x‖ ^ p :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    have hg_nn : 0 ≤ ∫ x in unitIntervalIco, ‖g x‖ ^ p :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    rw [hsf.eLpNorm_eq_integral_rpow_norm hp_ne0 ENNReal.ofReal_ne_top,
      hg.eLpNorm_eq_integral_rpow_norm hp_ne0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ← one_div,
      ← ENNReal.ofReal_rpow_of_nonneg hsf_nn (one_div_nonneg.mpr hp0.le),
      ← ENNReal.ofReal_rpow_of_nonneg hg_nn (one_div_nonneg.mpr hp0.le)]
    have hsf_eq :
        (∫ x in unitIntervalIco, ‖dyadicSquareFunction1D unitIntervalIco g x‖ ^ p) =
          ∫ x in unitIntervalIco, dyadicSquareFunction1D unitIntervalIco g x ^ p :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (dyadicSquareFunction1D_nonneg _ _ _)])
    have hmom := ENNReal.ofReal_le_ofReal
      (integral_dyadicSquareFunction1D_unitIntervalIco_rpow_le_two_mul hp hg)
    rw [← hsf_eq,
      ENNReal.ofReal_mul (Real.rpow_nonneg h2B_pos.le p),
      ← ENNReal.ofReal_rpow_of_nonneg h2B_pos.le hp0.le] at hmom
    calc ENNReal.ofReal
            (∫ x in unitIntervalIco, ‖dyadicSquareFunction1D unitIntervalIco g x‖ ^ p) ^ (1 / p)
        ≤ (ENNReal.ofReal (2 * martingaleBdgLowerConst p) ^ p *
            ENNReal.ofReal (∫ x in unitIntervalIco, |g x| ^ p)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hmom (by positivity)
      _ = ENNReal.ofReal (2 * martingaleBdgLowerConst p) *
            ENNReal.ofReal (∫ x in unitIntervalIco, |g x| ^ p) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ = ENNReal.ofReal (2 * martingaleBdgLowerConst p) *
            ENNReal.ofReal (∫ x in unitIntervalIco, ‖g x‖ ^ p) ^ (1 / p) := by
          simp only [Real.norm_eq_abs]

end SquareFunctionLp

/-! ### 2. Bridge to 1D Haar Wavelet Expansions -/

section HaarBridge

private lemma leftHalfIco_dyadicInterval1D_lp (k i : ℕ) :
    leftHalfIco ((i : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) (((i : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℤ))) =
      dyadicInterval1DEven (k : ℤ) (i : ℤ) := by
  have h2 : (2 : ℝ) ^ (-((k : ℤ) + 1)) = (2 : ℝ) ^ (-(k : ℤ)) / 2 := by
    rw [show -((k : ℤ) + 1) = -(k : ℤ) - 1 by ring, zpow_sub₀ two_ne_zero, zpow_one]
  rw [leftHalfIco_def, dyadicInterval1DEven_def, dyadicInterval1D_def, h2]
  push_cast; congr 1 <;> ring

private lemma rightHalfIco_dyadicInterval1D_lp (k i : ℕ) :
    rightHalfIco ((i : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) (((i : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℤ))) =
      dyadicInterval1DOdd (k : ℤ) (i : ℤ) := by
  have h2 : (2 : ℝ) ^ (-((k : ℤ) + 1)) = (2 : ℝ) ^ (-(k : ℤ)) / 2 := by
    rw [show -((k : ℤ) + 1) = -(k : ℤ) - 1 by ring, zpow_sub₀ two_ne_zero, zpow_one]
  rw [rightHalfIco_def, dyadicInterval1DOdd_def, dyadicInterval1D_def, h2]
  push_cast; congr 1 <;> ring

/-- Exact identification of the dyadic martingale difference on `dyadicInterval1D k i` ($i < 2^k$)
with the corresponding 1D Haar wavelet term `haarCoeff1D g (k + 1) i * haar1D (k + 1) i x`. -/
theorem dyadicDiff1D_dyadicInterval1D_eq_haarCoeff1D
    {g : ℝ → ℝ} {k i : ℕ}
    (hg : IntegrableOn g (dyadicInterval1D (k : ℤ) (i : ℤ)) volume)
    (hi : i < 2 ^ k) (x : ℝ) :
    dyadicDiff1D (dyadicInterval1D (k : ℤ) (i : ℤ)) g x =
      haarCoeff1D g (k + 1) i * haar1D (k + 1) i x := by
  set I : Set ℝ := dyadicInterval1D (k : ℤ) (i : ℤ)
  set IL : Set ℝ := dyadicInterval1DEven (k : ℤ) (i : ℤ)
  set IR : Set ℝ := dyadicInterval1DOdd (k : ℤ) (i : ℤ)
  have hI_sub : I ⊆ Set.Ico (0 : ℝ) 1 :=
    dyadicInterval1D_subset_Ico (Int.natCast_nonneg i) (by exact_mod_cast hi)
  have hsplit : I = IL ∪ IR := dyadicInterval1D_eq_even_union_odd (k : ℤ) (i : ℤ)
  have hdisj : Disjoint IL IR := disjoint_dyadicInterval1DEven_odd (k : ℤ) (i : ℤ)
  have hIL_sub : IL ⊆ I := hsplit ▸ Set.subset_union_left
  have hIR_sub : IR ⊆ I := hsplit ▸ Set.subset_union_right
  have hk' : i < haarPosBound (k + 1) := by simpa [haarPosBound_succ] using hi
  have hnorm : haarNormSq1D (k + 1) i = (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [haarNormSq1D_def, haarInner1D_def, setIntegral_Ico_haar1D_mul_haar1D_self hk']
    simp
  have hinner : haarInner1D g (k + 1) i = (∫ t in IL, g t) - ∫ t in IR, g t := by
    have hind :
        (Set.Ico (0 : ℝ) 1).indicator (fun t ↦ g t * haar1D (k + 1) i t) =
          I.indicator (fun t ↦ g t * haar1D (k + 1) i t) := by
      ext t
      by_cases ht : t ∈ I
      · rw [Set.indicator_of_mem (hI_sub ht), Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        by_cases htIco : t ∈ Set.Ico (0 : ℝ) 1
        · rw [Set.indicator_of_mem htIco, haar1D_succ_eq_zero_of_notMem ht, mul_zero]
        · rw [Set.indicator_of_notMem htIco]
    have h0 : haarInner1D g (k + 1) i = ∫ t in I, g t * haar1D (k + 1) i t := by
      rw [haarInner1D_def, ← integral_indicator measurableSet_Ico, hind,
        integral_indicator (measurableSet_dyadicInterval1D _ _)]
    rw [h0]
    have hmul : ∀ t, g t * haar1D (k + 1) i t = IL.indicator g t - IR.indicator g t := fun t ↦ by
      dsimp only [IL, IR]
      rw [haar1D_succ, ← dyadicInterval1DEven_def, ← dyadicInterval1DOdd_def, mul_sub]
      congr 1
      · by_cases ht : t ∈ dyadicInterval1DEven (k : ℤ) (i : ℤ) <;> simp [ht]
      · by_cases ht : t ∈ dyadicInterval1DOdd (k : ℤ) (i : ℤ) <;> simp [ht]
    simp_rw [hmul]
    dsimp only [IL, IR]
    rw [dyadicInterval1DEven_def, dyadicInterval1DOdd_def,
      integral_sub (hg.indicator (measurableSet_dyadicInterval1D _ _))
        (hg.indicator (measurableSet_dyadicInterval1D _ _)),
      setIntegral_indicator (measurableSet_dyadicInterval1D _ _),
      setIntegral_indicator (measurableSet_dyadicInterval1D _ _),
      ← dyadicInterval1DEven_def, ← dyadicInterval1DOdd_def,
      Set.inter_eq_right.mpr hIL_sub, Set.inter_eq_right.mpr hIR_sub]
  have hcoeff : haarCoeff1D g (k + 1) i =
      ((∫ t in IL, g t) - ∫ t in IR, g t) / (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [haarCoeff1D_def, hinner, hnorm]
  have hlt : (i : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) < ((i : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℤ)) :=
    mul_lt_mul_of_pos_right (lt_add_one _) (zpow_pos two_pos _)
  have hI_eq : I = Set.Ico ((i : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))
      (((i : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℤ))) := by
    dsimp only [I]; rw [dyadicInterval1D_def, Int.cast_natCast]
  have hvolI : volume.real I = (2 : ℝ) ^ (-(k : ℤ)) := volume_real_dyadicInterval1D _ _
  have hvolIL : volume.real IL = (2 : ℝ) ^ (-(k : ℤ)) / 2 := by
    dsimp only [IL]
    rw [dyadicInterval1DEven_def, volume_real_dyadicInterval1D,
      show -((k : ℤ) + 1) = -(k : ℤ) - 1 by ring, zpow_sub₀ two_ne_zero, zpow_one]
  have hvolIR : volume.real IR = (2 : ℝ) ^ (-(k : ℤ)) / 2 := by
    dsimp only [IR]
    rw [dyadicInterval1DOdd_def, volume_real_dyadicInterval1D,
      show -((k : ℤ) + 1) = -(k : ℤ) - 1 by ring, zpow_sub₀ two_ne_zero, zpow_one]
  have hint_split : ∫ t in I, g t = (∫ t in IL, g t) + ∫ t in IR, g t := by
    rw [hsplit, setIntegral_union hdisj (measurableSet_dyadicInterval1D _ _)
      (hg.mono_set hIL_sub) (hg.mono_set hIR_sub)]
  have h2pos : (2 : ℝ) ^ (-(k : ℤ)) ≠ 0 := zpow_ne_zero _ two_ne_zero
  rw [hI_eq, dyadicDiff1D_Ico hlt, intervalDiff_def,
    leftHalfIco_dyadicInterval1D_lp, rightHalfIco_dyadicInterval1D_lp, ← hI_eq]
  by_cases hxL : x ∈ IL
  · have hxR : x ∉ IR := Set.disjoint_left.mp hdisj hxL
    have hxI : x ∈ I := hIL_sub hxL
    have hhaar : haar1D (k + 1) i x = 1 := by
      rw [haar1D_succ, ← dyadicInterval1DEven_def, ← dyadicInterval1DOdd_def,
        Set.indicator_of_mem hxL, Set.indicator_of_notMem hxR, Pi.one_apply, sub_zero]
    rw [Set.indicator_of_mem hxL, Set.indicator_of_notMem hxR, Set.indicator_of_mem hxI,
      add_zero, hhaar, mul_one, hcoeff, setAverage_eq, setAverage_eq,
      smul_eq_mul, smul_eq_mul, hvolIL, hvolI, hint_split]
    field_simp; ring
  · by_cases hxR : x ∈ IR
    · have hxI : x ∈ I := hIR_sub hxR
      have hhaar : haar1D (k + 1) i x = -1 := by
        rw [haar1D_succ, ← dyadicInterval1DEven_def, ← dyadicInterval1DOdd_def,
          Set.indicator_of_notMem hxL, Set.indicator_of_mem hxR, Pi.one_apply, zero_sub]
      rw [Set.indicator_of_notMem hxL, Set.indicator_of_mem hxR, Set.indicator_of_mem hxI,
        zero_add, hhaar, mul_neg_one, hcoeff, setAverage_eq, setAverage_eq,
        smul_eq_mul, smul_eq_mul, hvolIR, hvolI, hint_split]
      field_simp; ring
    · have hxI : x ∉ I := by rw [hsplit, Set.mem_union, not_or]; exact ⟨hxL, hxR⟩
      have hhaar : haar1D (k + 1) i x = 0 := by
        rw [haar1D_succ, ← dyadicInterval1DEven_def, ← dyadicInterval1DOdd_def,
          Set.indicator_of_notMem hxL, Set.indicator_of_notMem hxR, sub_self]
      rw [Set.indicator_of_notMem hxL, Set.indicator_of_notMem hxR, Set.indicator_of_notMem hxI,
        hhaar, mul_zero]; ring

private lemma sum_dyadicGen1D_lp {β : Type*} [AddCommMonoid β] (n : ℕ) (g : Set ℝ → β) :
    (∑ I ∈ dyadicGen1D n, g I) =
      ∑ k ∈ Finset.range (2 ^ n), g (dyadicInterval1D (n : ℤ) (k : ℤ)) := by
  classical
  rw [dyadicGen1D_def, Finset.sum_image]
  intro _ _ _ _ h
  exact Int.ofNat.inj (dyadicInterval1D_inj h).2

private lemma haarPartialSq_le_dyadicSquareFunction1D_sq
    {g : ℝ → ℝ} (hg : IntegrableOn g unitIntervalIco volume) (N : ℕ) (x : ℝ) :
    ENNReal.ofReal (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (2 ^ k),
        |haarCoeff1D g (k + 1) i| ^ 2 *
          (dyadicInterval1D (k : ℤ) (i : ℤ)).indicator 1 x) ≤
      eDyadicSquareFunction1D unitIntervalIco g x ^ (2 : ℝ) := by
  have hterm : ∀ k ∈ Finset.range N, ∀ i ∈ Finset.range (2 ^ k),
      |haarCoeff1D g (k + 1) i| ^ 2 *
        (dyadicInterval1D (k : ℤ) (i : ℤ)).indicator (1 : ℝ → ℝ) x =
      (dyadicDiff1D (dyadicInterval1D (k : ℤ) (i : ℤ)) g x) ^ 2 := fun k _ i hi ↦ by
    have hik : i < 2 ^ k := Finset.mem_range.mp hi
    have hsub : dyadicInterval1D (k : ℤ) (i : ℤ) ⊆ unitIntervalIco :=
      dyadicInterval1D_subset_Ico (Int.natCast_nonneg i) (by exact_mod_cast hik)
    rw [← haar1D_succ_sq k i x, sq_abs,
      dyadicDiff1D_dyadicInterval1D_eq_haarCoeff1D (hg.mono_set hsub) hik x]
    ring
  have hsum_eq :
      (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (2 ^ k),
        |haarCoeff1D g (k + 1) i| ^ 2 *
          (dyadicInterval1D (k : ℤ) (i : ℤ)).indicator (1 : ℝ → ℝ) x) =
      ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (2 ^ k),
        (dyadicDiff1D (dyadicInterval1D (k : ℤ) (i : ℤ)) g x) ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i hi ↦ hterm k hk i hi
  have hnotMem : ∀ (k i : ℕ), x ∉ dyadicInterval1D (k : ℤ) (i : ℤ) →
      dyadicDiff1D (dyadicInterval1D (k : ℤ) (i : ℤ)) g x = 0 := fun k i hxi ↦ by
    have hlt : (i : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) < ((i : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℤ)) :=
      mul_lt_mul_of_pos_right (lt_add_one _) (zpow_pos two_pos _)
    have hI_eq : dyadicInterval1D (k : ℤ) (i : ℤ) =
        Set.Ico ((i : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))
          (((i : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℤ))) := by
      rw [dyadicInterval1D_def, Int.cast_natCast]
    rw [hI_eq] at hxi ⊢
    rw [dyadicDiff1D_Ico hlt, intervalDiff_of_notMem hxi]
  have hdisj_sum : ∀ k : ℕ,
      (∑ i ∈ Finset.range (2 ^ k),
        (dyadicDiff1D (dyadicInterval1D (k : ℤ) (i : ℤ)) g x) ^ 2) =
      (dyadicMartingale1D g (k + 1) x - dyadicMartingale1D g k x) ^ 2 := fun k ↦ by
    rw [dyadicMartingale1D_succ_sub, sum_dyadicGen1D_lp]
    symm
    by_cases hx : x ∈ unitIntervalIco
    · have hk₀ := Finset.mem_range.mpr (unitDyadicIdx_lt_two_pow (n := k) hx)
      have hzero : ∀ i ∈ Finset.range (2 ^ k), i ≠ unitDyadicIdx k x →
          dyadicDiff1D (dyadicInterval1D (k : ℤ) (i : ℤ)) g x = 0 := fun i hi hne ↦
        hnotMem k i fun hmem ↦ hne (unitDyadicIdx_eq_of_mem (Finset.mem_range.mp hi) hmem).symm
      rw [Finset.sum_eq_single_of_mem (unitDyadicIdx k x) hk₀ hzero,
        Finset.sum_eq_single_of_mem (unitDyadicIdx k x) hk₀
          (fun i hi hne ↦ by rw [hzero i hi hne, sq, mul_zero])]
    · have hzero : ∀ i ∈ Finset.range (2 ^ k),
          dyadicDiff1D (dyadicInterval1D (k : ℤ) (i : ℤ)) g x = 0 := fun i hi ↦
        hnotMem k i fun hmem ↦ hx (dyadicInterval1D_subset_Ico (Int.natCast_nonneg i)
          (by exact_mod_cast Finset.mem_range.mp hi) hmem)
      rw [Finset.sum_eq_zero hzero,
        Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, sq, mul_zero], sq, mul_zero]
  rw [hsum_eq]
  simp_rw [hdisj_sum]
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
    eDyadicSquareFunction1D_unitIntervalIco_sq_eq]
  exact sum_le_tsum (Finset.range N)

/-- $L^p([0, 1))$ inequality ($1 < p < \infty$) for the finite partial 1D Haar square function. -/
theorem integral_haarSquareFun1DPartial_rpow_le
    {g : ℝ → ℝ} {p : ℝ} (hp : 1 < p)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict unitIntervalIco)) (N : ℕ) :
    ∫ x in unitIntervalIco,
        (Real.sqrt (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (2 ^ k),
          |haarCoeff1D g (k + 1) i| ^ 2 *
            (dyadicInterval1D (k : ℤ) (i : ℤ)).indicator 1 x)) ^ p ≤
      (2 * martingaleBdgLowerConst p) ^ p * ∫ x in unitIntervalIco, |g x| ^ p := by
  let μ : Measure ℝ := volume.restrict unitIntervalIco
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := one_le_ofReal_of_one_lt hp
  have hg_int : IntegrableOn g unitIntervalIco volume := hg.integrable hp1
  let S_N : ℝ → ℝ := fun x ↦ Real.sqrt (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (2 ^ k),
    |haarCoeff1D g (k + 1) i| ^ 2 * (dyadicInterval1D (k : ℤ) (i : ℤ)).indicator 1 x)
  have hS_meas : Measurable S_N := by
    refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _ ↦
      Finset.measurable_sum _ fun i _ ↦ ?_)
    exact measurable_const.mul (measurable_const.indicator (measurableSet_dyadicInterval1D _ _))
  have hS_le : ∀ x : ℝ, ENNReal.ofReal (S_N x) ≤ eDyadicSquareFunction1D unitIntervalIco g x := by
    intro x
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (2 ^ k),
        |haarCoeff1D g (k + 1) i| ^ 2 *
          (dyadicInterval1D (k : ℤ) (i : ℤ)).indicator (1 : ℝ → ℝ) x :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    rw [show S_N x = Real.sqrt _ from rfl, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)]
    calc ENNReal.ofReal (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (2 ^ k),
            |haarCoeff1D g (k + 1) i| ^ 2 *
              (dyadicInterval1D (k : ℤ) (i : ℤ)).indicator 1 x) ^ (1 / 2 : ℝ)
        ≤ (eDyadicSquareFunction1D unitIntervalIco g x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (haarPartialSq_le_dyadicSquareFunction1D_sq hg_int N x)
            (by norm_num)
      _ = eDyadicSquareFunction1D unitIntervalIco g x := by
          rw [← ENNReal.rpow_mul]; norm_num
  have hsf_mem := memLp_dyadicSquareFunction1D_unitIntervalIco hp hg
  have hae_fin : ∀ᵐ x ∂μ, eDyadicSquareFunction1D unitIntervalIco g x < ⊤ := by
    have hlin_lt : (∫⁻ x, eDyadicSquareFunction1D unitIntervalIco g x ^ p ∂μ) < ⊤ :=
      (lintegral_eDyadicSquareFunction1D_unitIntervalIco_rpow_le hp hg).trans_lt
        ENNReal.ofReal_lt_top
    have hae_pow := ae_lt_top
      ((measurable_eDyadicSquareFunction1D unitIntervalIco g).pow_const p) hlin_lt.ne
    refine hae_pow.mono fun x hx ↦ ?_
    by_contra htop
    rw [eq_top_iff.mpr (le_of_not_gt htop), ENNReal.top_rpow_of_pos hp0] at hx
    exact lt_irrefl ⊤ hx
  have hae_le : (fun x ↦ S_N x ^ p) ≤ᵐ[μ]
      fun x ↦ dyadicSquareFunction1D unitIntervalIco g x ^ p := by
    filter_upwards [hae_fin] with x hx
    have h1 : S_N x ≤ dyadicSquareFunction1D unitIntervalIco g x := by
      rw [dyadicSquareFunction1D_def]
      exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp (hS_le x)
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) h1 hp0.le
  have hsf_int : Integrable (fun x ↦ dyadicSquareFunction1D unitIntervalIco g x ^ p) μ := by
    have h1 := hsf_mem.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    refine h1.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (dyadicSquareFunction1D_nonneg _ _ _)]
  have hS_int : Integrable (fun x ↦ S_N x ^ p) μ := by
    refine hsf_int.mono' (hS_meas.pow_const p).aestronglyMeasurable ?_
    filter_upwards [hae_le] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) p)]
    exact hx
  exact (integral_mono_ae hS_int hsf_int hae_le).trans
    (integral_dyadicSquareFunction1D_unitIntervalIco_rpow_le_two_mul hp hg)

end HaarBridge

/-! ### 3. Concrete Witnesses on `[0, 1)` -/

section Witnesses

private lemma dyadicDiff1D_dyadicInterval1D_eq_zero_of_const_on
    {ℓ a : ℤ} {f : ℝ → ℝ} {c : ℝ}
    (hc : ∀ y ∈ dyadicInterval1D ℓ a, f y = c) (x : ℝ) :
    dyadicDiff1D (dyadicInterval1D ℓ a) f x = 0 := by
  set aL : ℝ := (a : ℝ) * (2 : ℝ) ^ (-ℓ)
  set bR : ℝ := ((a : ℝ) + 1) * (2 : ℝ) ^ (-ℓ)
  have hlt : aL < bR := mul_lt_mul_of_pos_right (lt_add_one _) (zpow_pos two_pos _)
  have hI_eq : dyadicInterval1D ℓ a = Set.Ico aL bR := rfl
  rw [hI_eq, dyadicDiff1D_Ico hlt]
  by_cases hx : x ∈ Set.Ico aL bR
  · have havgL : (⨍ y in leftHalfIco aL bR, f y ∂volume) = c := by
      rw [setAverage_eq, leftHalfIco_def,
        setIntegral_congr_fun measurableSet_Ico
          (fun y hy ↦ hc y (hI_eq ▸ leftHalfIco_subset_Ico hlt.le hy)),
        ← leftHalfIco_def, setIntegral_const, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by rw [volume_real_leftHalfIco hlt.le]; linarith), one_mul]
    have havgR : (⨍ y in rightHalfIco aL bR, f y ∂volume) = c := by
      rw [setAverage_eq, rightHalfIco_def,
        setIntegral_congr_fun measurableSet_Ico
          (fun y hy ↦ hc y (hI_eq ▸ rightHalfIco_subset_Ico hlt.le hy)),
        ← rightHalfIco_def, setIntegral_const, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by rw [volume_real_rightHalfIco hlt.le]; linarith), one_mul]
    have havgI : (⨍ y in Set.Ico aL bR, f y ∂volume) = c := by
      rw [setAverage_eq,
        setIntegral_congr_fun measurableSet_Ico (fun y hy ↦ hc y (hI_eq ▸ hy)),
        setIntegral_const, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by rw [Real.volume_real_Ico_of_le hlt.le]; linarith), one_mul]
    rw [intervalDiff_def, havgL, havgR, havgI]
    rcases leftHalfIco_union_rightHalfIco hlt.le ▸ hx with hxL | hxR
    · have hxR := Set.disjoint_left.mp (disjoint_leftHalfIco_rightHalfIco aL bR) hxL
      rw [Set.indicator_of_mem hxL, Set.indicator_of_notMem hxR, Set.indicator_of_mem hx,
        add_zero, sub_self]
    · have hxL := Set.disjoint_right.mp (disjoint_leftHalfIco_rightHalfIco aL bR) hxR
      rw [Set.indicator_of_notMem hxL, Set.indicator_of_mem hxR, Set.indicator_of_mem hx,
        zero_add, sub_self]
  · exact intervalDiff_of_notMem hx f

private lemma dyadicDiff1D_haar1D_one_zero_zero (x : ℝ) :
    dyadicDiff1D (dyadicInterval1D (0 : ℤ) (0 : ℤ)) (haar1D 1 0) x = haar1D 1 0 x := by
  have hint : IntegrableOn (haar1D 1 0) (dyadicInterval1D (0 : ℤ) (0 : ℤ)) volume :=
    IntegrableOn.of_bound
      (by rw [volume_dyadicInterval1D]; exact ENNReal.ofReal_lt_top)
      (measurable_haar1D 1 0).aestronglyMeasurable 1
      (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact abs_haar1D_le_one 1 0 t)
  have hnorm1 : haarNormSq1D 1 0 = 1 := by
    rw [haarNormSq1D_def, haarInner1D_def,
      setIntegral_Ico_haar1D_mul_haar1D_self (by simp [haarPosBound_succ])]
    simp
  have hcoeff : haarCoeff1D (haar1D 1 0) 1 0 = 1 := by
    rw [haarCoeff1D_def, ← haarNormSq1D_def, hnorm1, div_one]
  have h := dyadicDiff1D_dyadicInterval1D_eq_haarCoeff1D hint zero_lt_one x
  simpa [hcoeff] using h

private lemma dyadicDiff1D_haar1D_one_zero_succ (m i : ℕ) (x : ℝ) :
    dyadicDiff1D (dyadicInterval1D ((m + 1 : ℕ) : ℤ) (i : ℤ)) (haar1D 1 0) x = 0 := by
  have hle : (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
  rcases dyadicInterval1D_subset_or_disjoint hle (a := (0 : ℤ)) (a' := (i : ℤ)) with
    hsub0 | hdisj0
  · refine dyadicDiff1D_dyadicInterval1D_eq_zero_of_const_on (c := 1) (fun y hy ↦ ?_) x
    have hy0 : y ∈ dyadicInterval1D (1 : ℤ) 0 := hsub0 hy
    have hy1 : y ∉ dyadicInterval1D (1 : ℤ) 1 :=
      Set.disjoint_left.mp (disjoint_dyadicInterval1D_of_ne (by norm_num)) hy0
    rw [haar1D_succ, Nat.cast_zero, mul_zero, zero_add,
      Set.indicator_of_mem hy0, Set.indicator_of_notMem hy1, Pi.one_apply, sub_zero]
  · rcases dyadicInterval1D_subset_or_disjoint hle (a := (1 : ℤ)) (a' := (i : ℤ)) with
      hsub1 | hdisj1
    · refine dyadicDiff1D_dyadicInterval1D_eq_zero_of_const_on (c := -1) (fun y hy ↦ ?_) x
      have hy1 : y ∈ dyadicInterval1D (1 : ℤ) 1 := hsub1 hy
      have hy0 : y ∉ dyadicInterval1D (1 : ℤ) 0 :=
        Set.disjoint_right.mp (disjoint_dyadicInterval1D_of_ne (by norm_num)) hy1
      rw [haar1D_succ, Nat.cast_zero, mul_zero, zero_add,
        Set.indicator_of_notMem hy0, Set.indicator_of_mem hy1, Pi.one_apply, zero_sub]
    · refine dyadicDiff1D_dyadicInterval1D_eq_zero_of_const_on (c := 0) (fun y hy ↦ ?_) x
      have hy0 : y ∉ dyadicInterval1D (1 : ℤ) 0 := Set.disjoint_left.mp hdisj0 hy
      have hy1 : y ∉ dyadicInterval1D (1 : ℤ) 1 := Set.disjoint_left.mp hdisj1 hy
      rw [haar1D_succ, Nat.cast_zero, mul_zero, zero_add,
        Set.indicator_of_notMem hy0, Set.indicator_of_notMem hy1, sub_self]

private lemma eDyadicSquareFunction1D_haar1D_one_zero (x : ℝ) :
    eDyadicSquareFunction1D unitIntervalIco (haar1D 1 0) x =
      ENNReal.ofReal ((haar1D 1 0 x) ^ 2) ^ (1 / 2 : ℝ) := by
  classical
  rw [eDyadicSquareFunction1D_def]
  congr 1
  rw [tsum_eq_single ((0 : ℤ), (0 : ℤ))]
  · have hsub0 : dyadicInterval1D (0 : ℤ) (0 : ℤ) ⊆ unitIntervalIco := by
      rw [unitIntervalIco_def]
      exact dyadicInterval1D_subset_Ico (ℓ := 0) le_rfl (by norm_num)
    simp [hsub0, dyadicDiff1D_haar1D_one_zero_zero]
  · rintro ⟨ℓ, a⟩ hne
    by_cases hsub : dyadicInterval1D ℓ a ⊆ unitIntervalIco
    · obtain ⟨n, hn⟩ := mem_dyadicSubintervals1D_unitIntervalIco_iff.mp
        (mem_dyadicSubintervals1D_iff.mpr ⟨isDyadicInterval1D_iff.mpr ⟨ℓ, a, rfl⟩, hsub⟩)
      obtain ⟨i, hi, heq⟩ := mem_dyadicGen1D_iff.mp hn
      obtain ⟨rfl, rfl⟩ := dyadicInterval1D_inj heq
      cases n with
      | zero =>
        obtain rfl : i = 0 := by simpa using hi
        exact (hne rfl).elim
      | succ m =>
        dsimp only
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hsub).elim),
          dyadicDiff1D_haar1D_one_zero_succ m i x]
        simp
    · exact ite_eq_right_iff.mpr fun h ↦ (hsub h).elim

private lemma dyadicSquareFunction1D_haar1D_one_zero_of_mem {x : ℝ}
    (hx : x ∈ unitIntervalIco) :
    dyadicSquareFunction1D unitIntervalIco (haar1D 1 0) x = 1 := by
  have hsq : (haar1D 1 0 x) ^ 2 = 1 := by
    have h := haar1D_succ_sq 0 0 x
    have hx0 : x ∈ dyadicInterval1D (0 : ℤ) (0 : ℤ) := by
      simpa [dyadicInterval1D_def, unitIntervalIco_def] using hx
    rw [sq, h]; simp [hx0]
  rw [dyadicSquareFunction1D_def, eDyadicSquareFunction1D_haar1D_one_zero, hsq,
    ENNReal.ofReal_one, ENNReal.one_rpow, ENNReal.toReal_one]

/-- Non-vacuity witness on $[0, 1)$: the fundamental Haar wavelet $g = h_{1, 0}$ has
$S_{[0, 1)} g(x) = 1$ everywhere on $[0, 1)$ and belongs to $L^p([0, 1))$ for every $p > 1$,
satisfying the lower BDG $L^p$ bound with strictly positive $L^p$ norm $1$. -/
theorem exists_nontrivial_dyadicSquareFunction1D_lp :
    ∃ g : ℝ → ℝ,
      (∀ x ∈ unitIntervalIco, dyadicSquareFunction1D unitIntervalIco g x = 1) ∧
      ∀ p : ℝ, 1 < p →
        MemLp g (ENNReal.ofReal p) (volume.restrict unitIntervalIco) ∧
        eLpNorm (dyadicSquareFunction1D unitIntervalIco g) (ENNReal.ofReal p)
          (volume.restrict unitIntervalIco) = 1 ∧
        ∫ x in unitIntervalIco, dyadicSquareFunction1D unitIntervalIco g x ^ p = 1 ∧
        ∫ x in unitIntervalIco, dyadicSquareFunction1D unitIntervalIco g x ^ p ≤
          martingaleBdgLowerConst p ^ p *
            ∫ x in unitIntervalIco, |g x - ∫ t in unitIntervalIco, g t| ^ p := by
  refine ⟨haar1D 1 0, fun _ hx ↦ dyadicSquareFunction1D_haar1D_one_zero_of_mem hx,
    fun p hp ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hg : MemLp (haar1D 1 0) (ENNReal.ofReal p) (volume.restrict unitIntervalIco) :=
    MemLp.of_bound (measurable_haar1D 1 0).aestronglyMeasurable 1
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_haar1D_le_one 1 0 x)
  have hae_one :
      dyadicSquareFunction1D unitIntervalIco (haar1D 1 0) =ᵐ[volume.restrict unitIntervalIco]
        fun _ ↦ (1 : ℝ) :=
    ae_restrict_of_forall_mem measurableSet_unitIntervalIco
      fun _ hx ↦ dyadicSquareFunction1D_haar1D_one_zero_of_mem hx
  have help :
      eLpNorm (dyadicSquareFunction1D unitIntervalIco (haar1D 1 0)) (ENNReal.ofReal p)
        (volume.restrict unitIntervalIco) = 1 := by
    rw [eLpNorm_congr_ae hae_one, eLpNorm_const' (1 : ℝ) hp_ne0 ENNReal.ofReal_ne_top,
      measure_univ, ENNReal.one_rpow, mul_one, eNorm_one]
  have hint :
      ∫ x in unitIntervalIco,
        dyadicSquareFunction1D unitIntervalIco (haar1D 1 0) x ^ p = 1 := by
    rw [integral_congr_ae (hae_one.mono fun x hx ↦ by rw [hx, Real.one_rpow]),
      setIntegral_const, smul_eq_mul, volume_real_unitIntervalIco, mul_one]
  exact ⟨hg, help, hint, integral_dyadicSquareFunction1D_unitIntervalIco_rpow_le hp hg⟩

/-- Kernel witness on $[0, 1)$: the constant function $g \equiv 1$ has $\|g\|_{L^p([0, 1))} = 1$
and $\int_{[0, 1)} |g|^p = 1$ for every $p > 1$, while $S_{[0, 1)} g \equiv 0$. -/
theorem exists_const_dyadicSquareFunction1D_zero_of_norm_one :
    ∃ g : ℝ → ℝ, (∀ x, dyadicSquareFunction1D unitIntervalIco g x = 0) ∧
      ∀ p : ℝ, 1 < p →
        MemLp g (ENNReal.ofReal p) (volume.restrict unitIntervalIco) ∧
        eLpNorm g (ENNReal.ofReal p) (volume.restrict unitIntervalIco) = 1 ∧
        ∫ x in unitIntervalIco, |g x| ^ p = 1 := by
  classical
  refine ⟨fun _ ↦ 1, fun x ↦ ?_, fun p hp ↦ ?_⟩
  · have hdiff : ∀ ℓ a : ℤ,
        dyadicDiff1D (dyadicInterval1D ℓ a) (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := fun ℓ a ↦
      dyadicDiff1D_dyadicInterval1D_eq_zero_of_const_on (c := 1) (fun _ _ ↦ rfl) x
    rw [dyadicSquareFunction1D_def, eDyadicSquareFunction1D_def]
    simp [hdiff]
  · have hp0 : 0 < p := zero_lt_one.trans hp
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hg : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal p)
        (volume.restrict unitIntervalIco) := memLp_const 1
    have help : eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal p)
        (volume.restrict unitIntervalIco) = 1 := by
      rw [eLpNorm_const' (1 : ℝ) hp_ne0 ENNReal.ofReal_ne_top, measure_univ, ENNReal.one_rpow,
        mul_one, eNorm_one]
    have hint : ∫ x in unitIntervalIco, |(1 : ℝ)| ^ p = 1 := by
      rw [abs_one, Real.one_rpow, setIntegral_const, smul_eq_mul,
        volume_real_unitIntervalIco, mul_one]
    exact ⟨hg, help, hint⟩

end Witnesses

end MeasureTheory
