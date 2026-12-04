module

public import PaperLib.Analysis.OperatorIdeal.HomogeneousAsymptotics.AllOrderBounds
public import TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier
public import TauCeti.Analysis.Pseudodifferential.OffDiagonalKernel
public import TauCeti.Analysis.Pseudodifferential.Symbol.Homogeneous

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Pseudolocality and Periodic Cube Operator Multipliers

Develops smooth cut-off homogeneous operator symbols of negative order $-\tau$ ($\tau > 0$),
off-diagonal pseudolocality in $\mathcal{S}_{p, \infty}^0$ ($p > 0$), and ambient periodic cube
Fourier multipliers on `EuclideanSpace ℝ (Fin d)` ($d \ge 1$):

1. **Smooth cut-off homogeneous operator symbols** (`MeasureTheory.Lp.cutoffHomogSymbol`,
   `MeasureTheory.Lp.cutoffHomogFreq`): packages a smooth $(-\tau)$-homogeneous map
   $X_\infty : \mathbb{R}^d \setminus \{0\} \to \mathcal{L}(H_1, H_2)$ into a smooth $S^{-\tau}$
   frequency multiplier agreeing with $X_\infty(\xi)$ for $\|\xi\| \ge 2$, and proves cobounded
   little-$o$ replacement in $\mathcal{S}_{d / \tau, \infty}^0$.
2. **Off-diagonal pseudolocality** (`MeasureTheory.Lp.memWeakSchattenZero_offDiagonal_symbol`,
   `MeasureTheory.Lp.memWeakSchattenZero_offDiagonal_operatorHomog`): for bounded measurable
   $S_1, S_2 \subseteq \mathbb{R}^d$ with disjoint closures,
   $\mathbf{1}_{S_1} \circ T_{b(2\pi \cdot)} \circ \mathbf{1}_{S_2}$ agrees with a smooth
   compactly supported integral operator via `TauCeti.Symbol.offDiagonalKernel`, hence lies in
   $\mathcal{S}_{p, \infty}^0$ for every $p > 0$.
3. **Periodic cube operator multipliers** (`MeasureTheory.Lp.periodicFourierMultiplierCLM`,
   `MeasureTheory.Lp.periodicCubeOperatorCLM`): constructs periodic Fourier multipliers on
   $Q^\circ_{c, L}$ extended by zero to $L^2(\mathbb{R}^d)$, diagonalized on
   `MeasureTheory.Lp.cubeFourierLp`.

## Main declarations

- `MeasureTheory.Lp.homogSymbolOfMap`, `MeasureTheory.Lp.cutoffHomogSymbol`,
  `MeasureTheory.Lp.cutoffHomogFreq`, `MeasureTheory.Lp.memLp_cutoffHomogFreq_two_pi`,
  `MeasureTheory.Lp.memWeakSchattenZero_indicator_sub_cutoffHomogFreq`: smooth cut-off homogeneous
  symbols and cobounded little-$o$ replacement.
- `MeasureTheory.Lp.memWeakSchattenZero_hilbertSchmidtIntegralCLM_of_contDiff_hasCompactSupport`,
  `MeasureTheory.Lp.memWeakSchattenZero_offDiagonal_symbol`,
  `MeasureTheory.Lp.memWeakSchattenZero_offDiagonal_operatorHomog`: off-diagonal pseudolocality in
  $\mathcal{S}_{p, \infty}^0$.
- `MeasureTheory.Lp.periodicFourierMultiplierCLM`, `MeasureTheory.Lp.mkBoundedSeq`,
  `MeasureTheory.Lp.periodicCubeOperatorCLM`,
  `MeasureTheory.Lp.periodicCubeOperatorCLM_toSpanSingleton_cubeFourierLp`,
  `MeasureTheory.Lp.indicatorMulCLM_comp_periodicCubeOperatorCLM_comp`: periodic cube operator
  multiplier API.
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate ComplexInnerProductSpace ContDiff ENNReal
  FourierTransform InnerProduct InnerProductSpace lp NNReal Pointwise RealInnerProductSpace
  SchwartzMap Topology

namespace MeasureTheory.Lp

/-! ### Section 1: Smooth Cut-Off Homogeneous Symbols and Cobounded Little-$o$ Replacement -/

section CutoffHomog

/-- Smooth homogeneous symbol on `CoordinateSpace d` of degree `-τ` associated with an
operator-valued map $X_\infty : \mathbb{R}^d \to \mathcal{L}(H_1, H_2)$ smooth away from $0$ and
positively homogeneous of degree $-\tau$. -/
def homogSymbolOfMap {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {d : ℕ} {τ : ℝ} (X_inf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] H₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ) :
    TauCeti.HomogeneousSymbol (TauCeti.CoordinateSpace d) (TauCeti.CoordinateSpace d)
      H₁ H₂ (-τ) :=
  TauCeti.HomogeneousSymbol.mk' (fun p ↦ X_inf p.2)
    (hX_cd.comp contDiffOn_snd fun _ hp ↦ hp)
    (fun _ ξ hξ t ht ↦ hX_hom t ht ξ hξ)

/-- Smooth cut-off symbol in $S^{-\tau}_{1, 0}(\mathbb{R}^d \times \mathbb{R}^d;
\mathcal{L}(H_1, H_2))$ obtained from `homogSymbolOfMap` via the canonical frequency cutoff
`default : TauCeti.FrequencyCutoff (CoordinateSpace d)` (equal to $0$ on $\|\xi\| \le 1$ and $1$ on
$\|\xi\| \ge 2$). -/
def cutoffHomogSymbol {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {d : ℕ} {τ : ℝ} (X_inf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] H₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ) :
    TauCeti.Symbol d H₁ H₂ (-τ) :=
  TauCeti.HomogeneousSymbol.cutoffSymbol default (homogSymbolOfMap X_inf hX_cd hX_hom)

/-- Smooth frequency profile $b(\xi) = (\text{cutoffHomogSymbol } X_\infty)(0, \xi)$ on
$\mathbb{R}^d$. -/
def cutoffHomogFreq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {d : ℕ} {τ : ℝ} (X_inf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] H₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ)
    (ξ : EuclideanSpace ℝ (Fin d)) : H₁ →L[ℂ] H₂ :=
  (cutoffHomogSymbol X_inf hX_cd hX_hom).coefficient (0, ξ)

theorem coefficient_cutoffHomogSymbol_eq_freq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {d : ℕ} {τ : ℝ} (X_inf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] H₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (cutoffHomogSymbol X_inf hX_cd hX_hom).coefficient p =
      cutoffHomogFreq X_inf hX_cd hX_hom p.2 := by
  rcases p with ⟨x, ξ⟩
  simp only [cutoffHomogFreq, cutoffHomogSymbol, TauCeti.HomogeneousSymbol.coefficient_cutoffSymbol,
    homogSymbolOfMap]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · rw [TauCeti.HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ,
      TauCeti.HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ]

theorem contDiff_cutoffHomogFreq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {d : ℕ} {τ : ℝ} (X_inf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] H₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ) :
    ContDiff ℝ ∞ (cutoffHomogFreq X_inf hX_cd hX_hom) :=
  (cutoffHomogSymbol X_inf hX_cd hX_hom).contDiff_coefficient.comp
    (contDiff_const.prodMk contDiff_id)

theorem cutoffHomogFreq_of_two_le_norm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {d : ℕ} {τ : ℝ} (X_inf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] H₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : 2 ≤ ‖ξ‖) :
    cutoffHomogFreq X_inf hX_cd hX_hom ξ = X_inf ξ := by
  have hne : ξ ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [cutoffHomogFreq, cutoffHomogSymbol,
    TauCeti.HomogeneousSymbol.coefficient_cutoffSymbol_of_two_le_norm _ _ hξ,
    homogSymbolOfMap, TauCeti.HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hne]

@[simp]
theorem cutoffHomogFreq_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {d : ℕ} {τ : ℝ} (X_inf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] H₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ) :
    cutoffHomogFreq X_inf hX_cd hX_hom 0 = 0 := by
  simp [cutoffHomogFreq, cutoffHomogSymbol]

theorem exists_norm_cutoffHomogFreq_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (X_inf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] H₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ξ, ‖cutoffHomogFreq X_inf hX_cd hX_hom ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-τ / 2)) ∧
      (∀ ξ, ‖cutoffHomogFreq X_inf hX_cd hX_hom ξ‖ ≤ C) := by
  obtain ⟨C, hC0, hC⟩ := (cutoffHomogSymbol X_inf hX_cd hX_hom).exists_bound {0}
    isCompact_singleton [] []
  have hbd : ∀ ξ, ‖cutoffHomogFreq X_inf hX_cd hX_hom ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-τ / 2) :=
    fun ξ ↦ by simpa [cutoffHomogFreq] using hC 0 rfl ξ
  refine ⟨C, hC0, hbd, fun ξ ↦ ?_⟩
  have h1 : (1 + ‖ξ‖ ^ 2) ^ (-τ / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖ξ‖]) (by linarith)
  exact (hbd ξ).trans ((mul_le_mul_of_nonneg_left h1 hC0).trans_eq (mul_one C))

theorem memLp_cutoffHomogFreq_two_pi {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (X_inf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] H₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ) :
    MemLp (fun η : EuclideanSpace ℝ (Fin d) ↦
      cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η)) ∞ volume := by
  obtain ⟨C, _, _, hC⟩ := exists_norm_cutoffHomogFreq_le hτ X_inf hX_cd hX_hom
  exact memLp_top_of_bound
    (((contDiff_cutoffHomogFreq X_inf hX_cd hX_hom).continuous.comp
      (continuous_id.const_smul (2 * Real.pi))).aestronglyMeasurable)
    C (.of_forall fun η ↦ hC _)

theorem exists_high_freq_cutoffHomogFreq_two_pi_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (X_inf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] H₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ η : EuclideanSpace ℝ (Fin d), 1 ≤ ‖η‖ →
      ‖cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η)‖ ≤ M₀ * ‖η‖ ^ (-τ) := by
  obtain ⟨C, hC0, hC, _⟩ := exists_norm_cutoffHomogFreq_le hτ X_inf hX_cd hX_hom
  refine ⟨C, hC0, fun η hη ↦ ?_⟩
  have hη_pos : 0 < ‖η‖ := zero_lt_one.trans_le hη
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hsq : ‖η‖ ^ 2 ≤ 1 + ‖(2 * Real.pi) • η‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le, mul_pow]
    have : 1 * ‖η‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    linarith
  have hrp : (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ (-τ / 2) ≤ ‖η‖ ^ (-τ) := by
    calc (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ (-τ / 2)
        ≤ (‖η‖ ^ 2) ^ (-τ / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hη_pos) hsq (by linarith)
      _ = ‖η‖ ^ (-τ) := by
          rw [← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul hη_pos.le]
          congr 1; push_cast; ring
  exact (hC ((2 * Real.pi) • η)).trans (mul_le_mul_of_nonneg_left hrp hC0)

/-- Cobounded little-$o$ replacement: if $X(\xi) - X_\infty(\xi) = o(\|\xi\|^{-\tau})$ as
$\|\xi\| \to \infty$, then $\mathbf{1}_S \circ (T_{X(2\pi \cdot)} - T_{b(2\pi \cdot)}) \in
\mathcal{S}_{d / \tau, \infty}^0$. -/
theorem memWeakSchattenZero_indicator_sub_cutoffHomogFreq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    {X X_inf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] H₂}
    (hX_lp : MemLp (fun η : EuclideanSpace ℝ (Fin d) ↦ X ((2 * Real.pi) • η)) ∞ volume)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ)
    (hX_asymp : Tendsto (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖X ξ - X_inf ξ‖ * ‖ξ‖ ^ τ)
      (Bornology.cobounded _) (𝓝 0)) :
    (indicatorMulCLM (F := H₂) S hS ∘L
      (operatorFourierMultiplierCLM (hX_lp.toLp (fun η ↦ X ((2 * Real.pi) • η))) -
        operatorFourierMultiplierCLM
          ((memLp_cutoffHomogFreq_two_pi hτ X_inf hX_cd hX_hom).toLp
            (fun η ↦ cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η))))).MemWeakSchattenZero
      ((d : ℝ) / τ) := by
  set hb_lp := memLp_cutoffHomogFreq_two_pi hτ X_inf hX_cd hX_hom
  set M_diff := hX_lp.toLp (fun η ↦ X ((2 * Real.pi) • η)) -
    hb_lp.toLp (fun η ↦ cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η))
  have hsub_op : operatorFourierMultiplierCLM (hX_lp.toLp _) -
      operatorFourierMultiplierCLM (hb_lp.toLp _) = operatorFourierMultiplierCLM M_diff :=
    (operatorFourierMultiplierCLM_sub _ _).symm
  rw [hsub_op]
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  -- Reduce to scalar matrix entries and apply
  -- `memWeakSchattenZero_indicator_fourierMultiplierCLM_of_ae_cobounded`.
  let b₁ := stdOrthonormalBasis ℂ H₁
  let b₂ := stdOrthonormalBasis ℂ H₂
  have hexp : indicatorMulCLM (F := H₂) S hS ∘L operatorFourierMultiplierCLM M_diff =
      ∑ i : Fin (Module.finrank ℂ H₁), ∑ j : Fin (Module.finrank ℂ H₂),
        ((toSpanSingleton ℂ (b₂ j)).compLpL 2 volume ∘L
          (indicatorMulCLM (F := ℂ) S hS ∘L
            fourierMultiplierCLM ℂ
              (((innerSL ℂ (b₂ j)).comp
                ((ContinuousLinearMap.apply ℂ H₂) (b₁ i))).compLp M_diff)) ∘L
          (innerSL ℂ (b₁ i)).compLpL 2 volume) := by
    ext1 u
    rw [operatorFourierMultiplierCLM_eq_sum_fourierMultiplierCLM M_diff, comp_apply, sum_apply,
      map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_apply, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [comp_apply]
    set f_ij := fourierMultiplierCLM ℂ
      (((innerSL ℂ (b₂ j)).comp ((ContinuousLinearMap.apply ℂ H₂) (b₁ i))).compLp M_diff)
      ((innerSL ℂ (b₁ i)).compLpL 2 volume u)
    refine Lp.ext ?_
    filter_upwards [coeFn_indicatorMulCLM (F := H₂) hS
        ((toSpanSingleton ℂ (b₂ j)).compLpL 2 volume f_ij),
      (toSpanSingleton ℂ (b₂ j)).coeFn_compLpL f_ij,
      (toSpanSingleton ℂ (b₂ j)).coeFn_compLpL (indicatorMulCLM (F := ℂ) S hS f_ij),
      coeFn_indicatorMulCLM (F := ℂ) hS f_ij] with x hx1 hx2 hx3 hx4
    rw [hx1, hx3, toSpanSingleton_apply]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, hx2, toSpanSingleton_apply, hx4, Set.indicator_of_mem hxS]
    · rw [Set.indicator_of_notMem hxS, hx4, Set.indicator_of_notMem hxS, zero_smul]
  rw [hexp]
  refine ContinuousLinearMap.MemWeakSchattenZero.sum hp_pos fun i _ ↦
    ContinuousLinearMap.MemWeakSchattenZero.sum hp_pos fun j _ ↦
      ContinuousLinearMap.MemWeakSchattenZero.comp_comp _ ?_ _
  set L_ij : (H₁ →L[ℂ] H₂) →L[ℂ] ℂ :=
    (innerSL ℂ (b₂ j)).comp ((ContinuousLinearMap.apply ℂ H₂) (b₁ i))
  have hL_norm : ‖L_ij‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun A ↦ by
    simp only [L_ij, comp_apply, innerSL_apply_apply, apply_apply, one_mul]
    calc ‖⟪b₂ j, A (b₁ i)⟫_ℂ‖ ≤ ‖b₂ j‖ * ‖A (b₁ i)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖A‖ * ‖b₁ i‖) := by
          rw [b₂.norm_eq_one j]; exact mul_le_mul_of_nonneg_left (A.le_opNorm _) zero_le_one
      _ = ‖A‖ := by rw [b₁.norm_eq_one i, one_mul, mul_one]
  refine memWeakSchattenZero_indicator_fourierMultiplierCLM_of_ae_cobounded hd hτ hS hS_bdd
    (L_ij.compLp M_diff) fun ε hε ↦ ?_
  have h2pi_pow_pos : 0 < (2 * Real.pi) ^ τ := Real.rpow_pos_of_pos Real.two_pi_pos τ
  have hε' : 0 < ε * (2 * Real.pi) ^ τ := mul_pos hε h2pi_pow_pos
  have hev : ∀ᶠ ξ : EuclideanSpace ℝ (Fin d) in Bornology.cobounded _,
      ‖X ξ - X_inf ξ‖ * ‖ξ‖ ^ τ ≤ ε * (2 * Real.pi) ^ τ := by
    filter_upwards [hX_asymp.eventually (Metric.closedBall_mem_nhds 0 hε')] with ξ hξ
    have hnn : 0 ≤ ‖X ξ - X_inf ξ‖ * ‖ξ‖ ^ τ :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    have h1 : |‖X ξ - X_inf ξ‖ * ‖ξ‖ ^ τ| ≤ ε * (2 * Real.pi) ^ τ := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hξ
    rwa [abs_of_nonneg hnn] at h1
  obtain ⟨R₀, -, hR₀⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hev
  refine ⟨max 1 (R₀ / (2 * Real.pi) + 1), ?_⟩
  filter_upwards [L_ij.coeFn_compLp M_diff, Lp.coeFn_sub (hX_lp.toLp _) (hb_lp.toLp _),
    hX_lp.coeFn_toLp, hb_lp.coeFn_toLp] with η hL hsub hXη hbη hη_ge
  have hη1 : 1 ≤ ‖η‖ := (le_max_left _ _).trans hη_ge
  have hη_pos : 0 < ‖η‖ := zero_lt_one.trans_le hη1
  have h2pi_ge2 : 2 ≤ ‖(2 * Real.pi) • η‖ := by
    rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le]
    nlinarith [Real.two_le_pi]
  have h2pi_R₀ : R₀ ≤ ‖(2 * Real.pi) • η‖ := by
    have h1 : R₀ / (2 * Real.pi) < ‖η‖ := by linarith [(le_max_right 1 _).trans hη_ge]
    rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le, mul_comm]
    exact ((div_lt_iff₀ Real.two_pi_pos).mp h1).le
  have hval : ((L_ij.compLp M_diff : Lp ℂ ∞ volume) : EuclideanSpace ℝ (Fin d) → ℂ) η =
      L_ij (X ((2 * Real.pi) • η) - X_inf ((2 * Real.pi) • η)) := by
    rw [hL, hsub, Pi.sub_apply, hXη, hbη,
      cutoffHomogFreq_of_two_le_norm X_inf hX_cd hX_hom h2pi_ge2]
  rw [hval]
  have hnorm_le : ‖L_ij (X ((2 * Real.pi) • η) - X_inf ((2 * Real.pi) • η))‖ ≤
      ‖X ((2 * Real.pi) • η) - X_inf ((2 * Real.pi) • η)‖ :=
    (L_ij.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)).trans_eq
      (one_mul _))
  have hprod : ‖X ((2 * Real.pi) • η) - X_inf ((2 * Real.pi) • η)‖ *
      ‖(2 * Real.pi) • η‖ ^ τ ≤ ε * (2 * Real.pi) ^ τ := hR₀ h2pi_R₀
  rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le,
    Real.mul_rpow Real.two_pi_pos.le hη_pos.le] at hprod
  calc ‖L_ij (X ((2 * Real.pi) • η) - X_inf ((2 * Real.pi) • η))‖ * ‖η‖ ^ τ
      ≤ ‖X ((2 * Real.pi) • η) - X_inf ((2 * Real.pi) • η)‖ * ‖η‖ ^ τ :=
        mul_le_mul_of_nonneg_right hnorm_le (Real.rpow_nonneg hη_pos.le τ)
    _ ≤ ε := by
        have h2 : (‖X ((2 * Real.pi) • η) - X_inf ((2 * Real.pi) • η)‖ * ‖η‖ ^ τ) *
            (2 * Real.pi) ^ τ ≤ ε * (2 * Real.pi) ^ τ := by
          linarith [hprod]
        exact le_of_mul_le_mul_right h2 h2pi_pow_pos

end CutoffHomog

/-! ### Section 2: Off-Diagonal Pseudolocality via Smooth Off-Diagonal Kernels -/

section Pseudolocal

/-- Any integral operator on $L^2(\mathbb{R}^d)$ with jointly smooth compactly supported kernel
$K \in C_c^\infty(\mathbb{R}^d \times \mathbb{R}^d)$ composed on the right with a bounded
multiplication operator belongs to $\mathcal{S}_{p, \infty}^0$ for every $p > 0$. -/
theorem memWeakSchattenZero_hilbertSchmidtIntegralCLM_of_contDiff_hasCompactSupport
    {d : ℕ} (hd : 1 ≤ d) {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK_cd : ContDiff ℝ ∞ (Function.uncurry K))
    (hK_supp : HasCompactSupport (Function.uncurry K))
    (hK_L2 : MemLp (Function.uncurry K) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume))
    {p : ℝ} (hp : 0 < p) :
    (hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry K))).MemWeakSchattenZero p := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  -- Choose Sobolev order `l` so high that `1 / 2 + l / d > 1 / p`.
  obtain ⟨l, hl⟩ : ∃ l : ℕ, 1 / p < (1 / 2 : ℝ) + (l : ℝ) / (d : ℝ) := by
    obtain ⟨l, hl⟩ := exists_nat_gt ((1 / p) * (d : ℝ))
    refine ⟨l, ?_⟩
    have : 1 / p < (l : ℝ) / (d : ℝ) := (lt_div_iff₀ hd_pos).mpr hl
    linarith
  -- Enclose `tsupport (uncurry K)` inside `openCube d L × openCube d L`.
  obtain ⟨R, hR⟩ := hK_supp.isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  let L : ℝ := max R 0 + 1
  have hL : 0 < L := by positivity
  have hsupp_slice : ∀ x, tsupport (K x) ⊆ openCube d L := fun x y hy ↦ by
    have hxy : (x, y) ∈ tsupport (Function.uncurry K) := by
      rw [tsupport, _root_.mem_closure_iff] at hy ⊢
      intro U hU hxyU
      obtain ⟨V₁, V₂, hV₁, hV₂, hxV₁, hyV₂, hprod⟩ := isOpen_prod_iff.mp hU x y hxyU
      obtain ⟨y', hy'V₂, hy'ne⟩ := hy V₂ hV₂ hyV₂
      exact ⟨(x, y'), hprod ⟨hxV₁, hy'V₂⟩, hy'ne⟩
    have hnorm : ‖(x, y)‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hxy
    rw [mem_openCube]
    intro i
    calc |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      _ ≤ ‖(x, y)‖ := norm_snd_le (x, y)
      _ ≤ R := hnorm
      _ < L := by dsimp [L]; linarith [le_max_left R 0]
  have hcd_slice : ∀ x, ContDiff ℝ l (K x) := fun x ↦
    (hK_cd.of_le (mod_cast le_top)).comp (contDiff_const.prodMk contDiff_id)
  have hderiv_L2 : ∀ j : Fin d,
      MemLp (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ l (K q.1) q.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ)))
        2 (volume.prod volume) := fun j ↦ by
    have hcont_map : Continuous fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ l (fun y ↦ Function.uncurry K (q.1, y)) q.2 :=
      _root_.ContDiff.continuous_iteratedFDeriv_prod_right hK_cd l (by simp)
    have hcont : Continuous fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ l (K q.1) q.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l ↦ EuclideanSpace ℝ (Fin d)) ℂ
        (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))).continuous.comp hcont_map
    have hcpt : HasCompactSupport fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ l (K q.1) q.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ)) := by
      refine HasCompactSupport.of_support_subset_isCompact hK_supp fun q hq ↦ ?_
      have h1 : q.2 ∈ tsupport (K q.1) := by
        have hsupp_f := support_iteratedFDeriv_subset (𝕜 := ℝ) l (f := K q.1)
        exact hsupp_f fun h0 ↦ hq (by dsimp only; rw [h0]; simp)
      rw [tsupport, _root_.mem_closure_iff] at h1 ⊢
      intro U hU hqU
      obtain ⟨V₁, V₂, hV₁, hV₂, hxV₁, hyV₂, hprod⟩ := isOpen_prod_iff.mp hU q.1 q.2 hqU
      obtain ⟨y', hy'V₂, hy'ne⟩ := h1 V₂ hV₂ hyV₂
      exact ⟨(q.1, y'), hprod ⟨hxV₁, hy'V₂⟩, hy'ne⟩
    exact hcont.memLp_of_hasCompactSupport hcpt
  set E_sum : ℝ := ∑ j : Fin d, ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ l (K q.1) q.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2
      ∂(volume.prod volume)
  have hE_nonneg : 0 ≤ E_sum :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  set M : ℝ := √E_sum
  have hM_sq : E_sum ≤ M ^ 2 := (Real.sq_sqrt hE_nonneg).ge
  have h1_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) ∞ volume :=
    memLp_top_of_bound aestronglyMeasurable_const 1 (.of_forall fun _ ↦ by simp)
  set a1 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) := h1_mem.toLp _
  have hmul_id : multiplicationOperator (E := ℂ) a1 = ContinuousLinearMap.id ℂ _ := by
    ext1 u
    refine Lp.ext ?_
    filter_upwards [multiplicationOperator_ae a1 u, h1_mem.coeFn_toLp] with y hy h1
    change ((multiplicationOperator a1) u : EuclideanSpace ℝ (Fin d) → ℂ) y = u y
    rw [hy, h1, one_smul]
  set T := hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry K))
  rw [ContinuousLinearMap.memWeakSchattenZero_iff_tendsto_zero hp]
  set C_bd : ℝ := (2 : ℝ) ^ ((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)) * (4 * L / Real.pi) ^ l *
    ‖a1‖ * M
  have hexp_pos : 0 < ((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)) - 1 / p := by linarith
  have htend_rhs : Tendsto (fun n : ℕ ↦
      C_bd * ((n + 1 : ℕ) : ℝ) ^ (1 / p - ((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hpow := ((tendsto_rpow_neg_atTop hexp_pos).comp hbase).const_mul C_bd
    simpa only [Function.comp_def, neg_sub, mul_zero] using hpow
  refine squeeze_zero' (.of_forall fun n ↦ mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (T.singularValue n).coe_nonneg)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) htend_rhs
  have hsv := singularValue_hilbertSchmidtIntegralCLM_comp_mul_le_of_sobolev hd hL l hK_L2
    (.of_forall hcd_slice) (.of_forall hsupp_slice) hderiv_L2 (Real.sqrt_nonneg _) hM_sq a1 hn
  rw [hmul_id, comp_id] at hsv
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  calc ((n + 1 : ℕ) : ℝ) ^ (1 / p) * (T.singularValue n : ℝ)
      ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / p) *
          (C_bd * ((n + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsv (Real.rpow_nonneg hn_pos.le _)
    _ = C_bd * (((n + 1 : ℕ) : ℝ) ^ (1 / p) *
          ((n + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)))) := by ring
    _ = C_bd * ((n + 1 : ℕ) : ℝ) ^ (1 / p - ((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ))) := by
        rw [← Real.rpow_add hn_pos, sub_eq_add_neg]

private theorem offDiagonal_symbol_agree_schwartz
    {d : ℕ} {m : ℝ} (a : TauCeti.Symbol d ℂ ℂ m)
    {b₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_eq : ∀ x ξ, a.coefficient (x, ξ) = b₀ ξ • ContinuousLinearMap.id ℂ ℂ)
    (hb₀_tg : b₀.HasTemperateGrowth)
    (hb₀_lp : MemLp (fun η : EuclideanSpace ℝ (Fin d) ↦ b₀ ((2 * Real.pi) • η)) ∞ volume)
    {S₁ : Set (EuclideanSpace ℝ (Fin d))} (hS₁ : MeasurableSet S₁)
    {ψ₁ ψ₂ ψ₂' : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ₂_cpt : HasCompactSupport ψ₂)
    (hdisj' : Disjoint (closure S₁) (tsupport ψ₂))
    (hψ₁_on : ∀ x ∈ S₁, ψ₁ x = 1)
    (hψ₂'_on_supp : ∀ y ∈ tsupport ψ₂, ψ₂' y = 1)
    {K₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK₀_def : ∀ x y, K₀ x y = (ψ₁ x : ℂ) * (a.offDiagonalKernel x y 1) * (ψ₂' y : ℂ))
    (hK₀_L2 : MemLp (Function.uncurry K₀) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume))
    (φ w : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hw_apply : ∀ y, w y = (ψ₂ y : ℂ) * φ y) :
    (indicatorMulCLM (F := ℂ) S₁ hS₁ ∘L
      fourierMultiplierCLM ℂ (hb₀_lp.toLp (fun η ↦ b₀ ((2 * Real.pi) • η)))) (w.toLp 2) =
    (indicatorMulCLM (F := ℂ) S₁ hS₁ ∘L
      hilbertSchmidtIntegralCLM (hK₀_L2.toLp (Function.uncurry K₀))) (w.toLp 2) := by
  have hrescaled_tg :
      (fun η : EuclideanSpace ℝ (Fin d) ↦ b₀ ((2 * Real.pi) • η)).HasTemperateGrowth :=
    hb₀_tg.comp (ContinuousLinearMap.lsmul ℝ ℝ (2 * Real.pi)).hasTemperateGrowth
  refine Lp.ext ?_
  set f_sch := SchwartzMap.fourierMultiplierCLM ℂ (fun η ↦ b₀ ((2 * Real.pi) • η)) w
  have hfm : fourierMultiplierCLM ℂ (hb₀_lp.toLp (fun η ↦ b₀ ((2 * Real.pi) • η)))
      (w.toLp 2) = f_sch.toLp 2 :=
    SchwartzMap.toLp_fourierMultiplierCLM_eq hrescaled_tg hb₀_lp w
  have hfm_ae : ((fourierMultiplierCLM ℂ (hb₀_lp.toLp (fun η ↦ b₀ ((2 * Real.pi) • η)))
      (w.toLp 2) : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] f_sch := by
    rw [hfm]; exact f_sch.coeFn_toLp 2
  filter_upwards [coeFn_indicatorMulCLM hS₁
      (fourierMultiplierCLM ℂ (hb₀_lp.toLp _) (w.toLp 2)),
    hfm_ae,
    coeFn_indicatorMulCLM hS₁
      (hilbertSchmidtIntegralCLM (hK₀_L2.toLp (Function.uncurry K₀)) (w.toLp 2)),
    coeFn_hilbertSchmidtIntegralCLM (hK₀_L2.toLp (Function.uncurry K₀)) (w.toLp 2),
    Measure.ae_ae_of_ae_prod hK₀_L2.coeFn_toLp] with x hx_l hsch hx_r hhs hK₀x
  simp only [comp_apply]
  rw [hx_l, hx_r]
  by_cases hxS₁ : x ∈ S₁
  · rw [Set.indicator_of_mem hxS₁, Set.indicator_of_mem hxS₁, hsch, hhs]
    have hq : SchwartzMap.fourierMultiplierCLM ℂ (fun η ↦ b₀ ((2 * Real.pi) • η)) w x =
        TauCeti.quantizeSchwartzValue a.coefficient w x := by
      rw [← TauCeti.quantizeSchwartzValue_eq_fourierMultiplierCLM hb₀_tg]
      exact congrArg (fun coeff ↦ TauCeti.quantizeSchwartzValue coeff w x)
        (funext fun ⟨x', ξ'⟩ ↦ (ha_eq x' ξ').symm)
    have hw_cpt : HasCompactSupport (w : EuclideanSpace ℝ (Fin d) → ℂ) := by
      refine HasCompactSupport.of_support_subset_isCompact hψ₂_cpt fun y hy ↦ ?_
      rw [Function.mem_support, hw_apply] at hy
      exact subset_tsupport ψ₂ fun h0 ↦ hy (by simp [h0])
    have hx_not_tsupp : x ∉ tsupport (w : EuclideanSpace ℝ (Fin d) → ℂ) := by
      intro hx_mem
      have hsub : tsupport (w : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ tsupport ψ₂ :=
        closure_minimal (fun y hy ↦ subset_tsupport ψ₂ fun h0 ↦
          hy (by rw [hw_apply, h0]; simp)) (isClosed_tsupport ψ₂)
      exact Disjoint.le_bot hdisj' ⟨subset_closure hxS₁, hsub hx_mem⟩
    rw [hq, a.quantizeSchwartzValue_eq_integral_offDiagonalKernel hw_cpt hx_not_tsupp]
    refine integral_congr_ae ?_
    filter_upwards [hK₀x, w.coeFn_toLp 2] with y hK₀y hwy
    rw [hK₀y, hwy, Function.uncurry_apply_pair, hw_apply, hK₀_def]
    by_cases hy0 : ψ₂ y = 0
    · simp [hy0]
    · have hy_one : ψ₂' y = 1 := hψ₂'_on_supp y (subset_tsupport ψ₂ hy0)
      have hlin : a.offDiagonalKernel x y ((ψ₂ y : ℂ) * φ y) =
          ((ψ₂ y : ℂ) * φ y) * a.offDiagonalKernel x y 1 := by
        simpa [smul_eq_mul] using (a.offDiagonalKernel x y).map_smul ((ψ₂ y : ℂ) * φ y) 1
      rw [hlin, hψ₁_on x hxS₁, hy_one, Complex.ofReal_one, one_mul, mul_one]
      ring
  · simp [hxS₁]

private theorem offDiagonal_symbol_indicator_comp_eq
    {d : ℕ} {m : ℝ} (a : TauCeti.Symbol d ℂ ℂ m)
    {b₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_eq : ∀ x ξ, a.coefficient (x, ξ) = b₀ ξ • ContinuousLinearMap.id ℂ ℂ)
    (hb₀_tg : b₀.HasTemperateGrowth)
    (hb₀_lp : MemLp (fun η : EuclideanSpace ℝ (Fin d) ↦ b₀ ((2 * Real.pi) • η)) ∞ volume)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    {ψ₁ ψ₂ ψ₂' : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ₂_cd : ContDiff ℝ ∞ ψ₂) (hψ₂_cpt : HasCompactSupport ψ₂)
    (hdisj' : Disjoint (closure S₁) (tsupport ψ₂))
    (hψ₁_on : ∀ x ∈ S₁, ψ₁ x = 1) (hψ₂_on : ∀ y ∈ S₂, ψ₂ y = 1)
    (hψ₂'_on_supp : ∀ y ∈ tsupport ψ₂, ψ₂' y = 1)
    {K₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK₀_def : ∀ x y, K₀ x y = (ψ₁ x : ℂ) * (a.offDiagonalKernel x y 1) * (ψ₂' y : ℂ))
    (hK₀_L2 : MemLp (Function.uncurry K₀) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume)) :
    indicatorMulCLM (F := ℂ) S₁ hS₁ ∘L
        fourierMultiplierCLM ℂ (hb₀_lp.toLp (fun η ↦ b₀ ((2 * Real.pi) • η))) ∘L
        indicatorMulCLM (F := ℂ) S₂ hS₂ =
      indicatorMulCLM (F := ℂ) S₁ hS₁ ∘L
        hilbertSchmidtIntegralCLM (hK₀_L2.toLp (Function.uncurry K₀)) ∘L
        indicatorMulCLM (F := ℂ) S₂ hS₂ := by
  obtain ⟨M_ψ, hM_ψ⟩ := hψ₂_cd.continuous.bounded_above_of_compact_support hψ₂_cpt
  ext1 u
  set v := indicatorMulCLM (F := ℂ) S₂ hS₂ u
  have hmem : v ∈ closure (Set.range (SchwartzMap.toLpCLM ℝ (E := EuclideanSpace ℝ (Fin d))
      ℂ 2 (μ := volume))) := by
    rw [(SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top).closure_range]
    exact mem_univ v
  obtain ⟨seq, hseq_range, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose φ hφ using hseq_range
  have hφ_lim : Tendsto (fun n ↦ (φ n).toLp 2) atTop (𝓝 v) := by
    convert hseq_lim using 2 with n; exact hφ n
  let w : ℕ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun n ↦
    (hψ₂_cpt.comp_left Complex.ofReal_zero |>.mul_right).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp hψ₂_cd).mul ((φ n).smooth ⊤))
  have hw_apply : ∀ n y, w n y = (ψ₂ y : ℂ) * φ n y := fun n y ↦
    HasCompactSupport.toSchwartzMap_toFun _ _ y
  let C_ψ : ℝ := max M_ψ 1
  have hC_ψ_nn : 0 ≤ C_ψ := le_trans zero_le_one (le_max_right M_ψ 1)
  have hw_dist : ∀ n, ‖(w n).toLp 2 volume - v‖ ≤ C_ψ * ‖(φ n).toLp 2 volume - v‖ := fun n ↦ by
    rw [Lp.norm_def, Lp.norm_def,
      ← ENNReal.toReal_ofReal hC_ψ_nn, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top _)) ?_
    have hpt : ∀ᵐ y ∂volume, ‖(((w n).toLp 2 volume - v : Lp ℂ 2 volume) :
        EuclideanSpace ℝ (Fin d) → ℂ) y‖ ≤
        C_ψ * ‖(((φ n).toLp 2 volume - v : Lp ℂ 2 volume) :
          EuclideanSpace ℝ (Fin d) → ℂ) y‖ := by
      filter_upwards [Lp.coeFn_sub ((w n).toLp 2 volume) v,
        Lp.coeFn_sub ((φ n).toLp 2 volume) v,
        (w n).coeFn_toLp 2 volume, (φ n).coeFn_toLp 2 volume,
        coeFn_indicatorMulCLM hS₂ u] with y hsub_w hsub_φ hw hφy hv
      rw [hsub_w, hsub_φ, Pi.sub_apply, Pi.sub_apply, hw, hw_apply, hφy]
      have hψ_le : |ψ₂ y| ≤ C_ψ := by
        have := hM_ψ y
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left M_ψ 1)
      have hv_eq : (ψ₂ y : ℂ) * (v : EuclideanSpace ℝ (Fin d) → ℂ) y =
          (v : EuclideanSpace ℝ (Fin d) → ℂ) y := by
        change (ψ₂ y : ℂ) * (indicatorMulCLM S₂ hS₂ u : EuclideanSpace ℝ (Fin d) → ℂ) y =
          (indicatorMulCLM S₂ hS₂ u : EuclideanSpace ℝ (Fin d) → ℂ) y
        rw [hv]
        by_cases hy : y ∈ S₂
        · simp [hy, hψ₂_on y hy]
        · simp [hy]
      have hdiff_eq : (ψ₂ y : ℂ) * φ n y - (v : EuclideanSpace ℝ (Fin d) → ℂ) y =
          (ψ₂ y : ℂ) * (φ n y - (v : EuclideanSpace ℝ (Fin d) → ℂ) y) := by
        rw [mul_sub, hv_eq]
      rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hψ_le (norm_nonneg _)
    calc eLpNorm (((w n).toLp 2 volume - v : Lp ℂ 2 volume)) 2 volume
        ≤ eLpNorm (((C_ψ • ((φ n).toLp 2 volume - v) : Lp ℂ 2 volume) :
            EuclideanSpace ℝ (Fin d) → ℂ)) 2 volume :=
          eLpNorm_mono_ae (Lp.aestronglyMeasurable ((w n).toLp 2 volume - v))
            (by
              filter_upwards [hpt,
                Lp.coeFn_smul C_ψ ((φ n).toLp 2 volume - v)] with y hy hsm
              rw [hsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC_ψ_nn]
              exact hy)
      _ = ENNReal.ofReal C_ψ * eLpNorm (((φ n).toLp 2 volume - v : Lp ℂ 2 volume)) 2 volume := by
          rw [eLpNorm_congr_ae (Lp.coeFn_smul C_ψ ((φ n).toLp 2 volume - v)),
            eLpNorm_const_smul, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
            Real.norm_of_nonneg hC_ψ_nn]
  have hw_lim : Tendsto (fun n ↦ (w n).toLp 2 volume) atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (.of_forall hw_dist) ?_
    simpa [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim).const_mul C_ψ
  set L_lhs := indicatorMulCLM (F := ℂ) S₁ hS₁ ∘L
    fourierMultiplierCLM ℂ (hb₀_lp.toLp (fun η ↦ b₀ ((2 * Real.pi) • η)))
  set L_rhs := indicatorMulCLM (F := ℂ) S₁ hS₁ ∘L
    hilbertSchmidtIntegralCLM (hK₀_L2.toLp (Function.uncurry K₀))
  have h_agree : ∀ n, L_lhs ((w n).toLp 2) = L_rhs ((w n).toLp 2) := fun n ↦
    offDiagonal_symbol_agree_schwartz a ha_eq hb₀_tg hb₀_lp hS₁ hψ₂_cpt hdisj' hψ₁_on
      hψ₂'_on_supp hK₀_def hK₀_L2 (φ n) (w n) (hw_apply n)
  have hlhs_lim : Tendsto (fun n ↦ L_lhs ((w n).toLp 2)) atTop (𝓝 (L_lhs v)) :=
    (L_lhs.continuous.tendsto v).comp hw_lim
  have hrhs_lim : Tendsto (fun n ↦ L_rhs ((w n).toLp 2)) atTop (𝓝 (L_rhs v)) :=
    (L_rhs.continuous.tendsto v).comp hw_lim
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun n ↦ (h_agree n).symm)

/-- **Scalar off-diagonal pseudolocality**: for any translation-invariant scalar symbol
$a \in S^m_{1, 0}(\mathbb{R}^d \times \mathbb{R}^d; \mathbb{C})$ (`a.coefficient (x, ξ) = b₀ ξ`)
with bounded rescaled frequency profile $b_0(2\pi \cdot) \in L^\infty(\mathbb{R}^d)$ and any bounded
measurable sets $S_1, S_2 \subseteq \mathbb{R}^d$ with disjoint closures,
$$\mathbf{1}_{S_1} \circ T_{b_0(2\pi \cdot)} \circ \mathbf{1}_{S_2} \in \mathcal{S}_{p, \infty}^0
  \qquad \text{for every } p > 0.$$ -/
theorem memWeakSchattenZero_offDiagonal_symbol
    {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (a : TauCeti.Symbol d ℂ ℂ m)
    {b₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_eq : ∀ x ξ, a.coefficient (x, ξ) = b₀ ξ • ContinuousLinearMap.id ℂ ℂ)
    (hb₀_lp : MemLp (fun η : EuclideanSpace ℝ (Fin d) ↦ b₀ ((2 * Real.pi) • η)) ∞ volume)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁ : MeasurableSet S₁) (hS₁_bdd : Bornology.IsBounded S₁)
    (hS₂ : MeasurableSet S₂) (hS₂_bdd : Bornology.IsBounded S₂)
    (hdisj : Disjoint (closure S₁) (closure S₂))
    {p : ℝ} (hp : 0 < p) :
    (indicatorMulCLM (F := ℂ) S₁ hS₁ ∘L
      fourierMultiplierCLM ℂ (hb₀_lp.toLp (fun η ↦ b₀ ((2 * Real.pi) • η))) ∘L
      indicatorMulCLM (F := ℂ) S₂ hS₂).MemWeakSchattenZero p := by
  have hK₁ : IsCompact (closure S₁) := hS₁_bdd.isCompact_closure
  have hK₂ : IsCompact (closure S₂) := hS₂_bdd.isCompact_closure
  obtain ⟨ψ₂, hψ₂_cd, _, hψ₂_one, hψ₂_cpt, hψ₂_tsupp⟩ :=
    hK₂.exists_contDiff_cutoff isClosed_closure.isOpen_compl
      (Disjoint.subset_compl_left hdisj)
  have hdisj' : Disjoint (closure S₁) (tsupport ψ₂) :=
    Disjoint.mono_right hψ₂_tsupp disjoint_compl_right
  obtain ⟨ψ₂', hψ₂'_cd, _, hψ₂'_one, hψ₂'_cpt, hψ₂'_tsupp⟩ :=
    hψ₂_cpt.exists_contDiff_cutoff isClosed_closure.isOpen_compl
      (Disjoint.subset_compl_left hdisj')
  have hdisj'' : Disjoint (closure S₁) (tsupport ψ₂') :=
    Disjoint.mono_right hψ₂'_tsupp disjoint_compl_right
  obtain ⟨ψ₁, hψ₁_cd, _, hψ₁_one, hψ₁_cpt, hψ₁_tsupp⟩ :=
    hK₁.exists_contDiff_cutoff (isClosed_tsupport ψ₂').isOpen_compl
      (Disjoint.subset_compl_right hdisj'')
  have hψ₁_on : ∀ x ∈ S₁, ψ₁ x = 1 := fun x hx ↦
    interior_subset (hψ₁_one (subset_closure hx))
  have hψ₂_on : ∀ y ∈ S₂, ψ₂ y = 1 := fun y hy ↦
    interior_subset (hψ₂_one (subset_closure hy))
  have hψ₂'_on_supp : ∀ y ∈ tsupport ψ₂, ψ₂' y = 1 := fun y hy ↦
    interior_subset (hψ₂'_one hy)
  let K₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x y ↦ (ψ₁ x : ℂ) * (a.offDiagonalKernel x y 1) * (ψ₂' y : ℂ)
  have htsupp_prod : tsupport (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ψ₁ q.1 * ψ₂' q.2) ⊆ {q | q.1 ≠ q.2} := by
    have hsub : Function.support (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ₁ q.1 * ψ₂' q.2) ⊆ tsupport ψ₁ ×ˢ tsupport ψ₂' := by
      rintro ⟨x, y⟩ hne
      have hx : ψ₁ x ≠ 0 := fun h ↦ hne (by simp [h])
      have hy : ψ₂' y ≠ 0 := fun h ↦ hne (by simp [h])
      exact ⟨subset_tsupport ψ₁ hx, subset_tsupport ψ₂' hy⟩
    have hcl : tsupport (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ₁ q.1 * ψ₂' q.2) ⊆ tsupport ψ₁ ×ˢ tsupport ψ₂' :=
      closure_minimal hsub ((isClosed_tsupport ψ₁).prod (isClosed_tsupport ψ₂'))
    rintro ⟨x, y⟩ hq hxy
    dsimp only at hxy
    subst hxy
    obtain ⟨hx1, hx2⟩ := hcl hq
    exact hψ₁_tsupp hx1 hx2
  have hK₀_cd : ContDiff ℝ ∞ (Function.uncurry K₀) := by
    have hprod_cd : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ₁ q.1 * ψ₂' q.2) :=
      (hψ₁_cd.comp contDiff_fst).mul (hψ₂'_cd.comp contDiff_snd)
    let ev1 : (ℂ →L[ℂ] ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.apply ℂ ℂ 1).restrictScalars ℝ
    have hoff_cd : ContDiffOn ℝ ∞ (ev1 ∘ Function.uncurry a.offDiagonalKernel) {q | q.1 ≠ q.2} :=
      ev1.contDiff.comp_contDiffOn a.contDiffOn_offDiagonalKernel
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | q.1 ≠ q.2} :=
      isOpen_ne_fun continuous_fst continuous_snd
    have hsmul : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (ψ₁ q.1 * ψ₂' q.2) • (ev1 ∘ Function.uncurry a.offDiagonalKernel) q) :=
      ContDiffOn.contDiff_smul_of_tsupport_subset hoff_cd hopen hprod_cd.contDiffOn htsupp_prod
    have hfun : Function.uncurry K₀ = fun q ↦
        (ψ₁ q.1 * ψ₂' q.2) • (ev1 ∘ Function.uncurry a.offDiagonalKernel) q := by
      ext ⟨x, y⟩
      change (ψ₁ x : ℂ) * (a.offDiagonalKernel x y 1) * (ψ₂' y : ℂ) =
        (ψ₁ x * ψ₂' y) • (a.offDiagonalKernel x y 1)
      rw [Complex.real_smul, Complex.ofReal_mul]
      ring
    rwa [hfun]
  have hK₀_supp : HasCompactSupport (Function.uncurry K₀) := by
    refine HasCompactSupport.of_support_subset_isCompact (hψ₁_cpt.prod hψ₂'_cpt) ?_
    rintro ⟨x, y⟩ hne
    have hx : ψ₁ x ≠ 0 := fun h ↦ hne (by simp [K₀, Function.uncurry, h])
    have hy : ψ₂' y ≠ 0 := fun h ↦ hne (by simp [K₀, Function.uncurry, h])
    exact ⟨subset_tsupport ψ₁ hx, subset_tsupport ψ₂' hy⟩
  have hK₀_L2 : MemLp (Function.uncurry K₀) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) :=
    hK₀_cd.continuous.memLp_of_hasCompactSupport hK₀_supp
  have hb₀_tg : b₀.HasTemperateGrowth := by
    let ev1 : (ℂ →L[ℂ] ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.apply ℂ ℂ 1).restrictScalars ℝ
    have h0_cd : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ a.coefficient (0, ξ)) :=
      a.contDiff_coefficient.comp (contDiff_const.prodMk contDiff_id)
    have hb₀_cd : ContDiff ℝ ∞ b₀ := by
      have h1 : b₀ = fun ξ ↦ ev1 (a.coefficient (0, ξ)) := by
        ext ξ; simp [ev1, ha_eq 0 ξ]
      rw [h1]
      exact ev1.contDiff.comp h0_cd
    refine Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow
      (m := m) hb₀_cd fun k ↦ ?_
    choose C hC0 hC using fun β : List (Fin d) ↦ a.exists_bound {0} isCompact_singleton [] β
    refine ⟨∑ w : Fin k → Fin d, C (List.ofFn w), fun ξ ↦ ?_⟩
    have h1 : b₀ = fun η ↦ ev1 (a.coefficient (0, η)) := by ext η; simp [ev1, ha_eq 0 η]
    rw [h1]
    refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv
      ((ev1.contDiff.comp h0_cd).of_le (mod_cast le_top)) ξ).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [ev1.coordinateDeriv_comp_left (List.ofFn w) (h0_cd.of_le (mod_cast le_top)) ξ]
    have hle := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).le_opNorm
      (TauCeti.coordinateDeriv (List.ofFn w) (fun η ↦ a.coefficient (0, η)) ξ)
    have hnorm1 : ‖ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)‖ ≤ 1 :=
      opNorm_le_bound _ zero_le_one fun L ↦ by simpa using L.le_opNorm 1
    have h2 : ‖ev1 (TauCeti.coordinateDeriv (List.ofFn w) (fun η ↦ a.coefficient (0, η)) ξ)‖ ≤
        ‖TauCeti.mixedDeriv [] (List.ofFn w) a.coefficient 0 ξ‖ := by
      simpa [ev1, TauCeti.mixedDeriv_def] using hle.trans
        ((mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg _)).trans_eq (one_mul _))
    simpa [List.length_ofFn] using h2.trans (hC (List.ofFn w) 0 rfl ξ)
  rw [offDiagonal_symbol_indicator_comp_eq a ha_eq hb₀_tg hb₀_lp hS₁ hS₂ hψ₂_cd hψ₂_cpt
    hdisj' hψ₁_on hψ₂_on hψ₂'_on_supp (fun _ _ ↦ rfl) hK₀_L2]
  exact ContinuousLinearMap.MemWeakSchattenZero.comp_comp _
    (memWeakSchattenZero_hilbertSchmidtIntegralCLM_of_contDiff_hasCompactSupport
      hd hK₀_cd hK₀_supp hK₀_L2 hp) _

/-- **Operator-valued off-diagonal pseudolocality** for `cutoffHomogFreq`: if $S_1, S_2 \subseteq
\mathbb{R}^d$ are bounded measurable with $\overline{S}_1 \cap \overline{S}_2 = \emptyset$, then
$$\mathbf{1}_{S_1} \circ T_{b(2\pi \cdot)} \circ \mathbf{1}_{S_2} \in \mathcal{S}_{p, \infty}^0
  \qquad \text{for every } p > 0.$$ -/
theorem memWeakSchattenZero_offDiagonal_operatorHomog
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    (X_inf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] H₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁ : MeasurableSet S₁) (hS₁_bdd : Bornology.IsBounded S₁)
    (hS₂ : MeasurableSet S₂) (hS₂_bdd : Bornology.IsBounded S₂)
    (hdisj : Disjoint (closure S₁) (closure S₂))
    {p : ℝ} (hp : 0 < p) :
    (indicatorMulCLM (F := H₂) S₁ hS₁ ∘L
      operatorFourierMultiplierCLM
        ((memLp_cutoffHomogFreq_two_pi hτ X_inf hX_cd hX_hom).toLp
          (fun η ↦ cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η))) ∘L
      indicatorMulCLM (F := H₁) S₂ hS₂).MemWeakSchattenZero p := by
  let b₁ := stdOrthonormalBasis ℂ H₁
  let b₂ := stdOrthonormalBasis ℂ H₂
  set hb_lp := memLp_cutoffHomogFreq_two_pi hτ X_inf hX_cd hX_hom
  set M := hb_lp.toLp (fun η ↦ cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η))
  have hexp : indicatorMulCLM (F := H₂) S₁ hS₁ ∘L operatorFourierMultiplierCLM M ∘L
      indicatorMulCLM (F := H₁) S₂ hS₂ =
      ∑ i : Fin (Module.finrank ℂ H₁), ∑ j : Fin (Module.finrank ℂ H₂),
        ((toSpanSingleton ℂ (b₂ j)).compLpL 2 volume ∘L
          (indicatorMulCLM (F := ℂ) S₁ hS₁ ∘L
            fourierMultiplierCLM ℂ
              (((innerSL ℂ (b₂ j)).comp ((ContinuousLinearMap.apply ℂ H₂) (b₁ i))).compLp M) ∘L
            indicatorMulCLM (F := ℂ) S₂ hS₂) ∘L
          (innerSL ℂ (b₁ i)).compLpL 2 volume) := by
    ext1 u
    rw [operatorFourierMultiplierCLM_eq_sum_fourierMultiplierCLM M, comp_apply, comp_apply,
      sum_apply, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_apply, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b₁, b₂, comp_apply]
    have hcomm₂ : (innerSL ℂ (b₁ i)).compLpL 2 volume (indicatorMulCLM S₂ hS₂ u) =
        indicatorMulCLM S₂ hS₂ ((innerSL ℂ (b₁ i)).compLpL 2 volume u) := by
      refine Lp.ext ?_
      filter_upwards [(innerSL ℂ (b₁ i)).coeFn_compLpL (indicatorMulCLM S₂ hS₂ u),
        coeFn_indicatorMulCLM hS₂ u,
        coeFn_indicatorMulCLM hS₂ ((innerSL ℂ (b₁ i)).compLpL 2 volume u),
        (innerSL ℂ (b₁ i)).coeFn_compLpL u] with y h1 h2 h3 h4
      rw [h1, h3, h2]
      by_cases hy : y ∈ S₂
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, h4]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, map_zero]
    rw [hcomm₂]
    set f_ij := fourierMultiplierCLM ℂ
      (((innerSL ℂ (b₂ j)).comp ((ContinuousLinearMap.apply ℂ H₂) (b₁ i))).compLp M)
      (indicatorMulCLM S₂ hS₂ ((innerSL ℂ (b₁ i)).compLpL 2 volume u))
    refine Lp.ext ?_
    filter_upwards [coeFn_indicatorMulCLM (F := H₂) hS₁
        ((toSpanSingleton ℂ (b₂ j)).compLpL 2 volume f_ij),
      (toSpanSingleton ℂ (b₂ j)).coeFn_compLpL f_ij,
      (toSpanSingleton ℂ (b₂ j)).coeFn_compLpL (indicatorMulCLM (F := ℂ) S₁ hS₁ f_ij),
      coeFn_indicatorMulCLM (F := ℂ) hS₁ f_ij] with x h1 h2 h3 h4
    rw [h1, h3, toSpanSingleton_apply]
    by_cases hx : x ∈ S₁
    · rw [Set.indicator_of_mem hx, h2, toSpanSingleton_apply, h4, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, h4, Set.indicator_of_notMem hx, zero_smul]
  rw [hexp]
  refine ContinuousLinearMap.MemWeakSchattenZero.sum hp fun i _ ↦
    ContinuousLinearMap.MemWeakSchattenZero.sum hp fun j _ ↦
      ContinuousLinearMap.MemWeakSchattenZero.comp_comp _ ?_ _
  -- Map `cutoffHomogSymbol` by `(T ↦ ⟪b₂ j, T (b₁ i)⟫ • id)` to obtain a scalar symbol in `S^{-τ}`.
  set L_ij : (H₁ →L[ℂ] H₂) →L[ℂ] ℂ :=
    (innerSL ℂ (b₂ j)).comp ((ContinuousLinearMap.apply ℂ H₂) (b₁ i))
  set Φ_ij : (H₁ →L[ℂ] H₂) →L[ℝ] (ℂ →L[ℂ] ℂ) :=
    ((ContinuousLinearMap.lsmul ℂ ℂ).comp L_ij).restrictScalars ℝ
  set a_ij : TauCeti.Symbol d ℂ ℂ (-τ) := (cutoffHomogSymbol X_inf hX_cd hX_hom).map Φ_ij
  let b₀ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ L_ij (cutoffHomogFreq X_inf hX_cd hX_hom ξ)
  have ha_eq : ∀ x ξ, a_ij.coefficient (x, ξ) = b₀ ξ • ContinuousLinearMap.id ℂ ℂ := fun x ξ ↦ by
    apply ContinuousLinearMap.ext; intro z
    simp [a_ij, Φ_ij, b₀, coefficient_cutoffHomogSymbol_eq_freq]
  have hb₀_lp : MemLp (fun η : EuclideanSpace ℝ (Fin d) ↦ b₀ ((2 * Real.pi) • η)) ∞ volume := by
    refine (Lp.memLp (L_ij.compLp M)).ae_eq ?_
    filter_upwards [L_ij.coeFn_compLp M, hb_lp.coeFn_toLp] with η h1 h2
    rw [h1, h2]
  have htoLp_eq : L_ij.compLp M = hb₀_lp.toLp (fun η ↦ b₀ ((2 * Real.pi) • η)) := by
    refine Lp.ext ?_
    filter_upwards [L_ij.coeFn_compLp M, hb_lp.coeFn_toLp, hb₀_lp.coeFn_toLp] with η h1 h2 h3
    rw [h1, h2, h3]
  rw [htoLp_eq]
  exact memWeakSchattenZero_offDiagonal_symbol hd a_ij ha_eq hb₀_lp hS₁ hS₁_bdd hS₂ hS₂_bdd hdisj hp

end Pseudolocal

/-! ### Section 3: Periodic Cube Multipliers -/

section PeriodicCube

/-- Scalar periodic Fourier multiplier on $L^2(Q^\circ_{c, L}; \mathbb{C})$ with bounded lattice
symbol $\sigma \in \ell^\infty(\mathbb{Z}^d, \mathbb{C})$, defined by conjugating
`lp.diagonalCLM σ` across `(cubeFourierBasis c hL).repr`. -/
def periodicFourierMultiplierCLM {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (σ : ℓ^∞(Fin d → ℤ, ℂ)) :
    Lp ℂ 2 (volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))) :=
  (cubeFourierBasis c hL).repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
    lp.diagonalCLM (p := 2) σ ∘L
    (cubeFourierBasis c hL).repr.toLinearIsometry.toContinuousLinearMap

@[simp]
theorem periodicFourierMultiplierCLM_cubeFourierBasis {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {L : ℝ} (hL : 0 < L) (σ : ℓ^∞(Fin d → ℤ, ℂ)) (k : Fin d → ℤ) :
    periodicFourierMultiplierCLM c hL σ (cubeFourierBasis c hL k) =
      σ k • cubeFourierBasis c hL k := by
  classical
  simp only [periodicFourierMultiplierCLM, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, HilbertBasis.repr_self, lp.diagonalCLM_single,
    mul_one]
  have hsingle : lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (σ k) =
      σ k • lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, HilbertBasis.repr_symm_single]

theorem norm_periodicFourierMultiplierCLM_le {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) (σ : ℓ^∞(Fin d → ℤ, ℂ)) :
    ‖periodicFourierMultiplierCLM c hL σ‖ ≤ ‖σ‖ :=
  opNorm_le_bound _ (norm_nonneg σ) fun f ↦ by
    simp only [periodicFourierMultiplierCLM, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
    calc ‖lp.diagonalCLM (p := 2) σ ((cubeFourierBasis c hL).repr f)‖
        ≤ ‖lp.diagonalCLM (p := 2) σ‖ * ‖(cubeFourierBasis c hL).repr f‖ :=
          (lp.diagonalCLM (p := 2) σ).le_opNorm _
      _ = ‖σ‖ * ‖f‖ := by rw [lp.norm_diagonalCLM, LinearIsometryEquiv.norm_map]

/-- Bounded $\ell^\infty(\mathbb{Z}^d, \mathbb{C})$ sequence built from a uniformly bounded
function on $\mathbb{Z}^d$. -/
@[expose] def mkBoundedSeq {ι : Type*} (f : ι → ℂ) {C : ℝ} (hf : ∀ k, ‖f k‖ ≤ C) : ℓ^∞(ι, ℂ) :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨k, rfl⟩; exact hf k⟩⟩

@[simp]
theorem mkBoundedSeq_apply {ι : Type*} (f : ι → ℂ) {C : ℝ} (hf : ∀ k, ‖f k‖ ≤ C) (k : ι) :
    mkBoundedSeq f hf k = f k := rfl

theorem norm_mkBoundedSeq_le {ι : Type*} (f : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ k, ‖f k‖ ≤ C) :
    ‖mkBoundedSeq f hf‖ ≤ C :=
  lp.norm_le_of_forall_le hC hf

/-- Ambient operator-valued periodic Fourier multiplier on $L^2(\mathbb{R}^d; H_1) \to
L^2(\mathbb{R}^d; H_2)$ supported on $Q^\circ_{c, L}$ for a uniformly bounded family
$M : (\mathrm{Fin}\;d \to \mathbb{Z}) \to (H_1 \toL[\mathbb{C}] H_2)$, assembled from its matrix
entries in `stdOrthonormalBasis` and extended by zero outside $Q^\circ_{c, L}$. -/
def periodicCubeOperatorCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (M : (Fin d → ℤ) → H₁ →L[ℂ] H₂) {C : ℝ} (hM : ∀ k, ‖M k‖ ≤ C) :
    Lp H₁ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp H₂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  let hQ := measurableSet_openEuclideanCube c L
  let b₁ := stdOrthonormalBasis ℂ H₁
  let b₂ := stdOrthonormalBasis ℂ H₂
  ∑ i : Fin (Module.finrank ℂ H₁), ∑ j : Fin (Module.finrank ℂ H₂),
    ((toSpanSingleton ℂ (b₂ j)).compLpL 2 volume ∘L
      (extendByZeroComapₗᵢ ℂ volume hQ).toContinuousLinearMap ∘L
      periodicFourierMultiplierCLM c hL
        (mkBoundedSeq (fun k ↦ ⟪b₂ j, (M k) (b₁ i)⟫_ℂ) (C := max C 0) fun k ↦ by
          calc ‖⟪b₂ j, (M k) (b₁ i)⟫_ℂ‖ ≤ ‖b₂ j‖ * ‖(M k) (b₁ i)‖ := norm_inner_le_norm _ _
            _ ≤ 1 * (‖M k‖ * ‖b₁ i‖) := by
                rw [b₂.norm_eq_one j]
                exact mul_le_mul_of_nonneg_left ((M k).le_opNorm _) zero_le_one
            _ = ‖M k‖ := by rw [b₁.norm_eq_one i, one_mul, mul_one]
            _ ≤ max C 0 := (hM k).trans (le_max_left C 0)) ∘L
      restrictComapCLM ℂ volume 2 hQ ∘L
      (innerSL ℂ (b₁ i)).compLpL 2 volume)

theorem periodicCubeOperatorCLM_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (M : (Fin d → ℤ) → H₁ →L[ℂ] H₂) {C : ℝ} (hM : ∀ k, ‖M k‖ ≤ C) :
    periodicCubeOperatorCLM c hL M hM =
      let hQ := measurableSet_openEuclideanCube c L
      let b₁ := stdOrthonormalBasis ℂ H₁
      let b₂ := stdOrthonormalBasis ℂ H₂
      ∑ i : Fin (Module.finrank ℂ H₁), ∑ j : Fin (Module.finrank ℂ H₂),
        ((toSpanSingleton ℂ (b₂ j)).compLpL 2 volume ∘L
          (extendByZeroComapₗᵢ ℂ volume hQ).toContinuousLinearMap ∘L
          periodicFourierMultiplierCLM c hL
            (mkBoundedSeq (fun k ↦ ⟪b₂ j, (M k) (b₁ i)⟫_ℂ) (C := max C 0) fun k ↦ by
              calc ‖⟪b₂ j, (M k) (b₁ i)⟫_ℂ‖ ≤ ‖b₂ j‖ * ‖(M k) (b₁ i)‖ := norm_inner_le_norm _ _
                _ ≤ 1 * (‖M k‖ * ‖b₁ i‖) := by
                    rw [b₂.norm_eq_one j]
                    exact mul_le_mul_of_nonneg_left ((M k).le_opNorm _) zero_le_one
                _ = ‖M k‖ := by rw [b₁.norm_eq_one i, one_mul, mul_one]
                _ ≤ max C 0 := (hM k).trans (le_max_left C 0)) ∘L
          restrictComapCLM ℂ volume 2 hQ ∘L
          (innerSL ℂ (b₁ i)).compLpL 2 volume) := by
  rw [periodicCubeOperatorCLM]

/-- Action of `periodicCubeOperatorCLM` on a vector-valued cube Fourier mode
`v • cubeFourierLp c hL k`: sends `v ⊗ e_{c, L, k}` to `(M k v) ⊗ e_{c, L, k}`. -/
theorem periodicCubeOperatorCLM_toSpanSingleton_cubeFourierLp {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (M : (Fin d → ℤ) → H₁ →L[ℂ] H₂) {C : ℝ} (hM : ∀ k, ‖M k‖ ≤ C)
    (v : H₁) (k : Fin d → ℤ) :
    periodicCubeOperatorCLM c hL M hM
        ((toSpanSingleton ℂ v).compLpL 2 volume (cubeFourierLp c hL k)) =
      (toSpanSingleton ℂ (M k v)).compLpL 2 volume (cubeFourierLp c hL k) := by
  let hQ := measurableSet_openEuclideanCube c L
  let b₁ := stdOrthonormalBasis ℂ H₁
  let b₂ := stdOrthonormalBasis ℂ H₂
  have hres_mode : restrictComapCLM ℂ volume 2 hQ (cubeFourierLp c hL k) =
      cubeFourierBasis c hL k := by
    refine Lp.ext ?_
    filter_upwards [coeFn_restrictComapCLM (𝕜 := ℂ) hQ (cubeFourierLp c hL k),
      (ae_restrict_iff_subtype hQ).mp (ae_restrict_of_ae (coeFn_cubeFourierLp c hL k)),
      coeFn_cubeFourierBasis c hL k] with x hx1 hx2 hx3
    rw [hx1, Function.comp_apply, hx2, Set.indicator_of_mem x.2, hx3]
  have hext_mode : extendByZeroComapₗᵢ ℂ volume hQ (cubeFourierBasis c hL k) =
      cubeFourierLp c hL k := by
    refine Lp.ext ?_
    have hsub : ∀ᵐ x ∂volume, x ∈ openEuclideanCube c L →
        Function.extend ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))
          (⇑(cubeFourierBasis c hL k)) 0 x = cubeFourierFun c L k x := by
      rw [← ae_restrict_iff' hQ, ae_restrict_iff_subtype hQ]
      filter_upwards [coeFn_cubeFourierBasis c hL k] with x hx
      rw [Subtype.coe_injective.extend_apply _ _ x, hx]
    filter_upwards [coeFn_extendByZeroComapₗᵢ (𝕜 := ℂ) hQ (cubeFourierBasis c hL k),
      hsub, coeFn_cubeFourierLp c hL k] with x hx1 hx2 hx3
    rw [hx1, hx3]
    by_cases hxQ : x ∈ openEuclideanCube c L
    · rw [Set.indicator_of_mem hxQ, hx2 hxQ]
    · rw [Set.indicator_of_notMem hxQ,
        Function.extend_apply' _ _ _ (fun ⟨z, hz⟩ ↦ hxQ (hz ▸ z.2)), Pi.zero_apply]
  have h_in : ∀ i : Fin (Module.finrank ℂ H₁),
      restrictComapCLM ℂ volume 2 hQ
        ((innerSL ℂ (b₁ i)).compLpL 2 volume
          ((toSpanSingleton ℂ v).compLpL 2 volume (cubeFourierLp c hL k))) =
      ⟪b₁ i, v⟫_ℂ • cubeFourierBasis c hL k := fun i ↦ by
    have h1 : (innerSL ℂ (b₁ i)).compLpL 2 volume
        ((toSpanSingleton ℂ v).compLpL 2 volume (cubeFourierLp c hL k)) =
        ⟪b₁ i, v⟫_ℂ • cubeFourierLp c hL k := by
      refine Lp.ext ?_
      filter_upwards [(innerSL ℂ (b₁ i)).coeFn_compLpL (p := 2) _,
        (toSpanSingleton ℂ v).coeFn_compLpL (cubeFourierLp c hL k),
        Lp.coeFn_smul (⟪b₁ i, v⟫_ℂ) (cubeFourierLp c hL k)] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3, Pi.smul_apply, toSpanSingleton_apply, innerSL_apply_apply,
        inner_smul_right, mul_comm, smul_eq_mul]
    rw [h1, map_smul, hres_mode]
  have hsum_op : periodicCubeOperatorCLM c hL M hM
      ((toSpanSingleton ℂ v).compLpL 2 volume (cubeFourierLp c hL k)) =
      ∑ i : Fin (Module.finrank ℂ H₁), ∑ j : Fin (Module.finrank ℂ H₂),
        (⟪b₁ i, v⟫_ℂ * ⟪b₂ j, (M k) (b₁ i)⟫_ℂ) •
          (toSpanSingleton ℂ (b₂ j)).compLpL 2 volume (cubeFourierLp c hL k) := by
    simp only [periodicCubeOperatorCLM, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b₁, b₂, comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [h_in i, map_smul, periodicFourierMultiplierCLM_cubeFourierBasis, mkBoundedSeq_apply,
      map_smul, map_smul, (extendByZeroComapₗᵢ ℂ volume hQ).map_smul, hext_mode, map_smul,
      smul_smul]
  rw [hsum_op]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin (Module.finrank ℂ H₁) ↦
      ∑ j : Fin (Module.finrank ℂ H₂), (⟪b₁ i, v⟫_ℂ * ⟪b₂ j, (M k) (b₁ i)⟫_ℂ) •
        (toSpanSingleton ℂ (b₂ j)).compLpL 2 volume (cubeFourierLp c hL k)),
    eventually_all.mpr fun i : Fin (Module.finrank ℂ H₁) ↦
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin (Module.finrank ℂ H₂) ↦
        (⟪b₁ i, v⟫_ℂ * ⟪b₂ j, (M k) (b₁ i)⟫_ℂ) •
          (toSpanSingleton ℂ (b₂ j)).compLpL 2 volume (cubeFourierLp c hL k)),
    eventually_all.mpr fun i : Fin (Module.finrank ℂ H₁) ↦
      eventually_all.mpr fun j : Fin (Module.finrank ℂ H₂) ↦
        Lp.coeFn_smul (⟪b₁ i, v⟫_ℂ * ⟪b₂ j, (M k) (b₁ i)⟫_ℂ)
          ((toSpanSingleton ℂ (b₂ j)).compLpL 2 volume (cubeFourierLp c hL k)),
    eventually_all.mpr fun j : Fin (Module.finrank ℂ H₂) ↦
      (toSpanSingleton ℂ (b₂ j)).coeFn_compLpL (cubeFourierLp c hL k),
    (toSpanSingleton ℂ (M k v)).coeFn_compLpL (cubeFourierLp c hL k)]
    with x hsum1 hsum2 hsmul hspan htarget
  rw [hsum1, htarget, toSpanSingleton_apply]
  have hsum_val : (∑ i : Fin (Module.finrank ℂ H₁),
      ((∑ j : Fin (Module.finrank ℂ H₂), (⟪b₁ i, v⟫_ℂ * ⟪b₂ j, (M k) (b₁ i)⟫_ℂ) •
        (toSpanSingleton ℂ (b₂ j)).compLpL 2 volume (cubeFourierLp c hL k) :
          Lp H₂ 2 volume) : EuclideanSpace ℝ (Fin d) → H₂) x) =
      ∑ i : Fin (Module.finrank ℂ H₁), ∑ j : Fin (Module.finrank ℂ H₂),
        (⟪b₁ i, v⟫_ℂ * ⟪b₂ j, (M k) (b₁ i)⟫_ℂ) • ((cubeFourierLp c hL k) x • b₂ j) :=
    Finset.sum_congr rfl fun i _ ↦ (hsum2 i).trans <| Finset.sum_congr rfl fun j _ ↦ by
      rw [hsmul i j, Pi.smul_apply, hspan j, toSpanSingleton_apply]
  rw [hsum_val]
  have hv_repr := b₁.sum_repr' v
  conv_rhs => rw [← hv_repr, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hM_repr := b₂.sum_repr' ((M k) (b₁ i))
  conv_rhs => rw [map_smul, ← hM_repr, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1; ring

/-- `periodicCubeOperatorCLM` is supported in $Q^\circ_{c, L}$ on both input and output:
$\mathbf{1}_{Q^\circ_{c, L}} \circ P \circ \mathbf{1}_{Q^\circ_{c, L}} = P$. -/
theorem indicatorMulCLM_comp_periodicCubeOperatorCLM_comp {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (M : (Fin d → ℤ) → H₁ →L[ℂ] H₂) {C : ℝ} (hM : ∀ k, ‖M k‖ ≤ C) :
    indicatorMulCLM (F := H₂) (openEuclideanCube c L) (measurableSet_openEuclideanCube c L) ∘L
        periodicCubeOperatorCLM c hL M hM ∘L
        indicatorMulCLM (F := H₁) (openEuclideanCube c L) (measurableSet_openEuclideanCube c L) =
      periodicCubeOperatorCLM c hL M hM := by
  let hQ := measurableSet_openEuclideanCube c L
  have hres_ind : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      restrictComapCLM ℂ volume 2 hQ (indicatorMulCLM (openEuclideanCube c L) hQ f) =
        restrictComapCLM ℂ volume 2 hQ f := fun f ↦ by
    refine Lp.ext ?_
    filter_upwards [coeFn_restrictComapCLM (𝕜 := ℂ) hQ
        (indicatorMulCLM (openEuclideanCube c L) hQ f),
      coeFn_restrictComapCLM (𝕜 := ℂ) hQ f,
      (ae_restrict_iff_subtype hQ).mp
        (ae_restrict_of_ae (coeFn_indicatorMulCLM hQ f))] with x h1 h2 h3
    rw [h1, h2, Function.comp_apply, Function.comp_apply, h3, Set.indicator_of_mem x.2]
  have hind_ext :
      ∀ g : Lp ℂ 2 (volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))),
        indicatorMulCLM (openEuclideanCube c L) hQ (extendByZeroComapₗᵢ ℂ volume hQ g) =
          extendByZeroComapₗᵢ ℂ volume hQ g := fun g ↦ by
    refine Lp.ext ?_
    filter_upwards [coeFn_indicatorMulCLM hQ (extendByZeroComapₗᵢ ℂ volume hQ g),
      coeFn_extendByZeroComapₗᵢ (𝕜 := ℂ) hQ g] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ openEuclideanCube c L
    · simp [hx]
    · rw [Set.indicator_of_notMem hx, h2,
        Function.extend_apply' _ _ _ (fun ⟨z, hz⟩ ↦ hx (hz ▸ z.2)), Pi.zero_apply]
  ext1 u
  simp only [periodicCubeOperatorCLM, comp_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [LinearIsometry.coe_toContinuousLinearMap]
  have hcomm_in : (innerSL ℂ (stdOrthonormalBasis ℂ H₁ i)).compLpL 2 volume
      (indicatorMulCLM (openEuclideanCube c L) hQ u) =
      indicatorMulCLM (openEuclideanCube c L) hQ
        ((innerSL ℂ (stdOrthonormalBasis ℂ H₁ i)).compLpL 2 volume u) := by
    refine Lp.ext ?_
    filter_upwards [(innerSL ℂ (stdOrthonormalBasis ℂ H₁ i)).coeFn_compLpL (p := 2) _,
      coeFn_indicatorMulCLM (F := H₁) hQ u, coeFn_indicatorMulCLM (F := ℂ) hQ _,
      (innerSL ℂ (stdOrthonormalBasis ℂ H₁ i)).coeFn_compLpL (p := 2) u] with x h1 h2 h3 h4
    rw [h1, h3, h2]
    by_cases hx : x ∈ openEuclideanCube c L
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, map_zero]
  rw [hcomm_in, hres_ind]
  set g := periodicFourierMultiplierCLM c hL _
    (restrictComapCLM ℂ volume 2 hQ
      ((innerSL ℂ (stdOrthonormalBasis ℂ H₁ i)).compLpL 2 volume u))
  set eg : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := extendByZeroComapₗᵢ ℂ volume hQ g
  have hcomm_out : indicatorMulCLM (openEuclideanCube c L) hQ
      ((toSpanSingleton ℂ (stdOrthonormalBasis ℂ H₂ j)).compLpL 2 volume eg) =
      (toSpanSingleton ℂ (stdOrthonormalBasis ℂ H₂ j)).compLpL 2 volume
        (indicatorMulCLM (openEuclideanCube c L) hQ eg) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_indicatorMulCLM (F := H₂) hQ
        ((toSpanSingleton ℂ (stdOrthonormalBasis ℂ H₂ j)).compLpL 2 volume eg),
      (toSpanSingleton ℂ (stdOrthonormalBasis ℂ H₂ j)).coeFn_compLpL eg,
      (toSpanSingleton ℂ (stdOrthonormalBasis ℂ H₂ j)).coeFn_compLpL
        (indicatorMulCLM (F := ℂ) (openEuclideanCube c L) hQ eg),
      coeFn_indicatorMulCLM (F := ℂ) hQ eg] with x h1 h2 h3 h4
    rw [h1, h3, toSpanSingleton_apply]
    by_cases hx : x ∈ openEuclideanCube c L
    · rw [Set.indicator_of_mem hx, h2, toSpanSingleton_apply, h4, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, h4, Set.indicator_of_notMem hx, zero_smul]
  rw [hcomm_out, hind_ext]

end PeriodicCube

end MeasureTheory.Lp

end
