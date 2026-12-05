module

public import PaperLib.Analysis.PDE.ChannelStokes.FourierStripFlux
public import PaperLib.Analysis.PDE.ChannelStokes.StripZeroTrace

import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Stream-Function Modes and `H¹` Solenoidal Correspondence on the Channel Strip

This module builds on `FourierStripFlux` and `StripZeroTrace` to establish:

* **Pettis measurability for `CrossSectionL2`-valued mode families**:
  `aestronglyMeasurable_crossSectionL2_of_forall_inner_testCrossToL2` and
  `aestronglyMeasurable_deriv_crossSectionL2`.
* **Clamped stream-function embedding and mode energy**: `h2ZeroToCrossL2`,
  `coeFn_h2ZeroToCrossL2`, `streamModeEnergy`, `streamModeEnergy_def`, `streamModeEnergy_nonneg`.
* **`H¹` solenoidal velocity / stream-mode correspondence**:
  `exists_stripH1Solenoidal_of_streamModes` and `exists_streamModes_of_stripH1Solenoidal`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace TauCeti.PDE.ChannelStokes

open PaperLib.Analysis.PDE.ChannelStokes

private abbrev μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

private abbrev Ioo1 : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

private abbrev I1 : Set ℝ := Set.Icc (-1 : ℝ) 1

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

private lemma lp_norm_sq_eq_integral' {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
    Nat.cast_ofNat, show (2 : ℝ)⁻¹ * 2 = 1 from by norm_num, Real.rpow_one]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    ((Lp.aestronglyMeasurable f).norm.pow 2)]
  congr 1
  refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [ENNReal.rpow_two, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma crossSectionL2_norm_sq (f : CrossSectionL2) :
    ‖f‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖(f : ℝ → ℂ) y‖ ^ 2 := by
  rw [lp_norm_sq_eq_integral', intervalIntegral.integral_of_le neg_one_le_one,
    integral_Ioc_eq_integral_Ioo]

/-! ### Section 1: Cross-Sectional Pettis Measurability -/

section CrossSectionMeasurability

private lemma jacobiMeasure_zero_zero_eq : Polynomial.jacobiMeasure 0 0 = μY := by
  rw [Polynomial.jacobiMeasure_def]
  have hw : (fun x : ℝ ↦ ENNReal.ofReal (Polynomial.jacobiWeight 0 0 x)) = 1 := by
    ext x
    rw [Polynomial.jacobiWeight_def, Real.rpow_zero, Real.rpow_zero, mul_one, ENNReal.ofReal_one]
    rfl
  rw [hw, withDensity_one]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

private lemma separableSpace_of_hilbertBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ℕ ℂ E) : SeparableSpace E := by
  let Q : Type := Σ n : ℕ, Fin n → ℚ × ℚ
  let qVec (q : Q) : E :=
    ∑ i : Fin q.1, (((q.2 i).1 : ℂ) + ((q.2 i).2 : ℂ) * Complex.I) • b i
  refine ⟨⟨Set.range qVec, Set.countable_range qVec, fun v ↦ ?_⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, (b.repr v i : ℂ) • b i)
      atTop (𝓝 v) :=
    (b.hasSum_repr v).tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨n, hn⟩ := hlim (ε / 2) (half_pos hε)
  have hdist0 : dist (∑ i ∈ Finset.range n, (b.repr v i : ℂ) • b i) v < ε / 2 := hn n le_rfl
  have happrox : ∀ i : Fin n, ∃ p : ℚ × ℚ,
      ‖(((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - (b.repr v i : ℂ))‖ <
        ε / (2 * ((n : ℝ) + 1)) := by
    intro i
    have hδ : (0 : ℝ) < ε / (4 * ((n : ℝ) + 1)) := by positivity
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
      (show (b.repr v i : ℂ).re - ε / (4 * ((n : ℝ) + 1)) <
        (b.repr v i : ℂ).re + ε / (4 * ((n : ℝ) + 1)) by linarith)
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn
      (show (b.repr v i : ℂ).im - ε / (4 * ((n : ℝ) + 1)) <
        (b.repr v i : ℂ).im + ε / (4 * ((n : ℝ) + 1)) by linarith)
    refine ⟨(r, s), ?_⟩
    have hz : ((r : ℂ) + (s : ℂ) * Complex.I) - (b.repr v i : ℂ) =
        (((r : ℝ) - (b.repr v i : ℂ).re : ℝ) : ℂ) +
          (((s : ℝ) - (b.repr v i : ℂ).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hz]
    calc ‖(((r : ℝ) - (b.repr v i : ℂ).re : ℝ) : ℂ) +
            (((s : ℝ) - (b.repr v i : ℂ).im : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(((r : ℝ) - (b.repr v i : ℂ).re : ℝ) : ℂ)‖ +
            ‖(((s : ℝ) - (b.repr v i : ℂ).im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(r : ℝ) - (b.repr v i : ℂ).re| + |(s : ℝ) - (b.repr v i : ℂ).im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ < ε / (4 * ((n : ℝ) + 1)) + ε / (4 * ((n : ℝ) + 1)) :=
          add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
      _ = ε / (2 * ((n : ℝ) + 1)) := by
          have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
  choose f hf using happrox
  refine ⟨qVec ⟨n, f⟩, Set.mem_range_self _, ?_⟩
  have hsum_eq : ∑ i ∈ Finset.range n, (b.repr v i : ℂ) • b i =
      ∑ i : Fin n, (b.repr v (i : ℕ) : ℂ) • b (i : ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range]
  have hdiff_norm : dist (qVec ⟨n, f⟩)
      (∑ i ∈ Finset.range n, (b.repr v i : ℂ) • b i) < ε / 2 := by
    rw [dist_eq_norm, hsum_eq]
    dsimp only [qVec]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin n,
            ((((f i).1 : ℂ) + ((f i).2 : ℂ) * Complex.I) • b (i : ℕ) -
              (b.repr v (i : ℕ) : ℂ) • b (i : ℕ))‖
        ≤ ∑ i : Fin n,
            ‖(((f i).1 : ℂ) + ((f i).2 : ℂ) * Complex.I) • b (i : ℕ) -
              (b.repr v (i : ℕ) : ℂ) • b (i : ℕ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin n,
            ‖(((f i).1 : ℂ) + ((f i).2 : ℂ) * Complex.I) - (b.repr v (i : ℕ) : ℂ)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← sub_smul, norm_smul, b.orthonormal.norm_eq_one, mul_one]
      _ ≤ ∑ _i : Fin n, (ε / (2 * ((n : ℝ) + 1))) :=
          Finset.sum_le_sum fun i _ ↦ (hf i).le
      _ = (n : ℝ) * (ε / (2 * ((n : ℝ) + 1))) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < ((n : ℝ) + 1) * (ε / (2 * ((n : ℝ) + 1))) := by gcongr; linarith
      _ = ε / 2 := by
          have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp
  have htri := dist_triangle (qVec ⟨n, f⟩) (∑ i ∈ Finset.range n, (b.repr v i : ℂ) • b i) v
  rw [dist_comm (qVec ⟨n, f⟩) v] at htri
  linarith

private lemma separableSpace_crossSectionL2 : SeparableSpace CrossSectionL2 := by
  have hSep : SeparableSpace (Lp ℂ 2 (Polynomial.jacobiMeasure 0 0)) :=
    separableSpace_of_hilbertBasis
      (Polynomial.jacobiHilbertBasis ℂ (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0))
  change SeparableSpace (Lp ℂ 2 μY)
  rw [← jacobiMeasure_zero_zero_eq]
  exact hSep

/-- Pettis measurability criterion in `CrossSectionL2` from pairings against `testCrossToL2 ψ`. -/
theorem aestronglyMeasurable_crossSectionL2_of_forall_inner_testCrossToL2
    {F : ℝ → CrossSectionL2}
    (hF : ∀ ψ : 𝓓(⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ),
      AEStronglyMeasurable (fun ξ : ℝ ↦ ⟪testCrossToL2 ψ, F ξ⟫_ℂ) volume) :
    AEStronglyMeasurable F volume := by
  let _ : SeparableSpace CrossSectionL2 := separableSpace_crossSectionL2
  let S : Submodule ℂ CrossSectionL2 := Submodule.span ℂ (Set.range testCrossToL2)
  have hS_orth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    have hae : ∀ᵐ _ξ : ℝ ∂volume, g = 0 := by
      refine ae_eq_zero_of_inner_testCrossToL2_ae_zero (F := fun _ : ℝ ↦ g) fun ψ ↦ ?_
      exact Eventually.of_forall fun _ ↦
        (Submodule.mem_orthogonal S g).1 hg (testCrossToL2 ψ) (Submodule.subset_span ⟨ψ, rfl⟩)
    have hne : NeBot (ae (volume : Measure ℝ)) := by
      refine ae_neBot.2 fun h0 ↦ ?_
      have h1 : (volume : Measure ℝ) (Set.Ioo 0 1) = 0 := by simp [h0]
      simp at h1
    obtain ⟨_, hξ⟩ := hae.exists
    exact hξ
  have hS_dense : S.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.2 hS_orth
  have hS_meas : ∀ u ∈ S, AEStronglyMeasurable (fun ξ : ℝ ↦ ⟪u, F ξ⟫_ℂ) volume := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨ψ, rfl⟩
      exact hF ψ
    | zero =>
      exact aestronglyMeasurable_const.congr (.of_forall fun _ ↦ (inner_zero_left _).symm)
    | add x y _ _ hx hy =>
      exact (hx.add hy).congr (.of_forall fun _ ↦ (inner_add_left _ _ _).symm)
    | smul c x _ hx =>
      exact (hx.const_mul (starRingEnd ℂ c)).congr
        (.of_forall fun _ ↦ (inner_smul_left _ _ _).symm)
  refine (TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℂ)).2 fun v ↦ ?_
  have hv_mem : v ∈ closure (S : Set CrossSectionL2) := by
    rw [← Submodule.topologicalClosure_coe, hS_dense]
    exact Submodule.mem_top
  rw [Metric.mem_closure_iff] at hv_mem
  have hseq : ∀ n : ℕ, ∃ u : CrossSectionL2, u ∈ S ∧ dist v u < 1 / ((n : ℝ) + 1) :=
    fun n ↦ hv_mem (1 / ((n : ℝ) + 1)) (by positivity)
  choose u hu_mem hu_dist using hseq
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hS_meas (u n) (hu_mem n)) ?_
  refine Eventually.of_forall fun ξ ↦ ?_
  have hu_lim : Tendsto u atTop (𝓝 v) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (dist_comm (u n) v ▸ hu_dist n).le)
      (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)))
  exact ((continuous_inner.comp (continuous_id.prodMk continuous_const)).tendsto v).comp hu_lim

private lemma pairing_of_isInH1_ae' {f g : CrossSectionL2} {w : ℝ → ℂ}
    (hw : TauCeti.IsInH1Interval (-1) 1 w)
    (hw_ae : w =ᵐ[μY] (f : ℝ → ℂ)) (hdw_ae : deriv w =ᵐ[μY] (g : ℝ → ℂ))
    (ψ : 𝓓(Ioo1, ℝ)) :
    ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (g : ℝ → ℂ) y =
      -∫ y in (-1 : ℝ)..1, Complex.ofReal (deriv (ψ : ℝ → ℝ) y) * (f : ℝ → ℂ) y := by
  have hψ_cd : ContDiff ℝ ∞ (fun y : ℝ ↦ (ψ y : ℂ)) := Complex.ofRealCLM.contDiff.comp ψ.contDiff
  have hψ_h1 : TauCeti.IsInH1Interval (-1) 1 (fun y : ℝ ↦ (ψ y : ℂ)) :=
    TauCeti.isInH1Interval_of_contDiff (hψ_cd.of_le (by simp))
  have hbd (y : ℝ) (hy : |y| = 1) : (ψ y : ℂ) = 0 := by
    have hy0 : (ψ : ℝ → ℝ) y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have h := ψ.tsupport_subset hm
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hy with rfl | rfl <;> simp at h
    rw [hy0, Complex.ofReal_zero]
  have hψ_z : TauCeti.IsInH1ZeroInterval (-1) 1 (fun y : ℝ ↦ (ψ y : ℂ)) :=
    TauCeti.isInH1ZeroInterval_iff.2 ⟨hψ_h1, hbd (-1) (by norm_num), hbd 1 (by norm_num)⟩
  have hderiv_ψ (y : ℝ) :
      deriv (fun t : ℝ ↦ (ψ t : ℂ)) y = Complex.ofReal (deriv (ψ : ℝ → ℝ) y) := by
    have hd : HasDerivAt (ψ : ℝ → ℝ) (deriv (ψ : ℝ → ℝ) y) y :=
      (ψ.contDiff.differentiable (by simp) y).hasDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd).deriv
  have hibp := TauCeti.integral_deriv_mul_star_of_h1Zero neg_one_le_one hw hψ_z
  have hL : ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (g : ℝ → ℂ) y =
      ∫ y in (-1 : ℝ)..1, deriv w y * star (ψ y : ℂ) := by
    rw [intervalIntegral.integral_of_le neg_one_le_one,
      intervalIntegral.integral_of_le neg_one_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hdw_ae] with y hy
    rw [hy, Complex.star_def, Complex.conj_ofReal, mul_comm]
  have hR : -∫ y in (-1 : ℝ)..1, Complex.ofReal (deriv (ψ : ℝ → ℝ) y) * (f : ℝ → ℂ) y =
      -∫ y in (-1 : ℝ)..1, w y * star (deriv (fun t : ℝ ↦ (ψ t : ℂ)) y) := by
    congr 1
    rw [intervalIntegral.integral_of_le neg_one_le_one,
      intervalIntegral.integral_of_le neg_one_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hw_ae] with y hy
    rw [hy, hderiv_ψ y, Complex.star_def, Complex.conj_ofReal, mul_comm]
  rw [hL, hR, hibp]

/-- If `F : ℝ → CrossSectionL2` is `AEStronglyMeasurable` and `Fy : ℝ → CrossSectionL2` is a.e.
the vertical `H¹(-1, 1; ℂ)` derivative of `F`, then `Fy` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_deriv_crossSectionL2
    {F Fy : ℝ → CrossSectionL2}
    (hF : AEStronglyMeasurable F volume)
    (h_h1 : ∀ᵐ ξ : ℝ ∂volume, ∃ w : ℝ → ℂ, TauCeti.IsInH1Interval (-1) 1 w ∧
      w =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (F ξ : ℝ → ℂ) ∧
      deriv w =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (Fy ξ : ℝ → ℂ)) :
    AEStronglyMeasurable Fy volume := by
  refine aestronglyMeasurable_crossSectionL2_of_forall_inner_testCrossToL2 fun ψ ↦ ?_
  let dψ : 𝓓(Ioo1, ℝ) := _root_.TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ
  have hdψ_coe (y : ℝ) : (dψ : ℝ → ℝ) y = deriv (ψ : ℝ → ℝ) y := by
    have h1 := congrFun (_root_.TestFunction.coe_lineDerivCLM ψ (1 : ℝ)) y
    have hd : HasDerivAt (ψ : ℝ → ℝ) (deriv (ψ : ℝ → ℝ) y) y :=
      (ψ.contDiff.differentiable (by simp) y).hasDerivAt
    have h2 : lineDeriv ℝ (ψ : ℝ → ℝ) y (1 : ℝ) = deriv (ψ : ℝ → ℝ) y := by
      simp [hd.hasFDerivAt.hasLineDerivAt (1 : ℝ) |>.lineDeriv]
    exact h1.trans h2
  have hae : (fun ξ : ℝ ↦ ⟪testCrossToL2 ψ, Fy ξ⟫_ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ -⟪testCrossToL2 dψ, F ξ⟫_ℂ := by
    filter_upwards [h_h1] with ξ ⟨w, hw, hw_ae, hdw_ae⟩
    rw [inner_testCrossToL2, inner_testCrossToL2, pairing_of_isInH1_ae' hw hw_ae hdw_ae ψ]
    congr 1
  exact ((aestronglyMeasurable_const (b := testCrossToL2 dψ)).inner hF).neg.congr hae.symm

end CrossSectionMeasurability

/-! ### Section 2: Clamped Stream-Function Mode Embedding and `H¹` Correspondence -/

section StreamH1Correspondence

/-- Canonical contractive embedding `H₀²(-1, 1; ℂ) →L[ℂ] CrossSectionL2`. -/
def h2ZeroToCrossL2 : H2ZeroComplex →L[ℂ] CrossSectionL2 :=
  LinearMap.mkContinuous
    ({ toFun := fun φ ↦
         (TauCeti.isInL2Interval_iff.1
           φ.2.isInH2Interval.isInH1Interval.isInL2Interval).toLp φ.1
       map_add' := fun φ₁ φ₂ ↦ by
         apply Lp.ext
         filter_upwards
           [(TauCeti.isInL2Interval_iff.1
              (φ₁ + φ₂).2.isInH2Interval.isInH1Interval.isInL2Interval).coeFn_toLp,
            Lp.coeFn_add
              ((TauCeti.isInL2Interval_iff.1
                φ₁.2.isInH2Interval.isInH1Interval.isInL2Interval).toLp φ₁.1)
              ((TauCeti.isInL2Interval_iff.1
                φ₂.2.isInH2Interval.isInH1Interval.isInL2Interval).toLp φ₂.1),
            (TauCeti.isInL2Interval_iff.1
              φ₁.2.isInH2Interval.isInH1Interval.isInL2Interval).coeFn_toLp,
            (TauCeti.isInL2Interval_iff.1
              φ₂.2.isInH2Interval.isInH1Interval.isInL2Interval).coeFn_toLp]
           with y h1 h2 h3 h4
         rw [h1, h2, Pi.add_apply, h3, h4]; rfl
       map_smul' := fun c φ ↦ by
         apply Lp.ext
         filter_upwards
           [(TauCeti.isInL2Interval_iff.1
              (c • φ).2.isInH2Interval.isInH1Interval.isInL2Interval).coeFn_toLp,
            Lp.coeFn_smul c
              ((TauCeti.isInL2Interval_iff.1
                φ.2.isInH2Interval.isInH1Interval.isInL2Interval).toLp φ.1),
            (TauCeti.isInL2Interval_iff.1
              φ.2.isInH2Interval.isInH1Interval.isInL2Interval).coeFn_toLp]
           with y h1 h2 h3
         rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]; rfl } :
      H2ZeroComplex →ₗ[ℂ] CrossSectionL2)
    1 fun φ ↦ by
      change ‖((TauCeti.isInL2Interval_iff.1
        φ.2.isInH2Interval.isInH1Interval.isInL2Interval).toLp φ.1 : CrossSectionL2)‖ ≤ 1 * ‖φ‖
      rw [one_mul]
      have hsq : ‖((TauCeti.isInL2Interval_iff.1
          φ.2.isInH2Interval.isInH1Interval.isInL2Interval).toLp φ.1 : CrossSectionL2)‖ ^ 2 ≤
          ‖φ‖ ^ 2 := by
        rw [crossSectionL2_norm_sq, h2ZeroComplex_norm_sq_apply]
        calc ∫ y in (-1 : ℝ)..1,
                ‖((TauCeti.isInL2Interval_iff.1
                  φ.2.isInH2Interval.isInH1Interval.isInL2Interval).toLp φ.1 : ℝ → ℂ) y‖ ^ 2
            = ∫ y in (-1 : ℝ)..1, ‖φ.1 y‖ ^ 2 := by
                rw [intervalIntegral.integral_of_le neg_one_le_one,
                  intervalIntegral.integral_of_le neg_one_le_one,
                  integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
                refine integral_congr_ae ?_
                filter_upwards [(TauCeti.isInL2Interval_iff.1
                  φ.2.isInH2Interval.isInH1Interval.isInL2Interval).coeFn_toLp] with y hy
                rw [hy]
          _ ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (deriv φ.1) y‖ ^ 2 :=
              integral_norm_sq_le_integral_deriv2_sq_of_h2Zero φ.2
      nlinarith [norm_nonneg ((TauCeti.isInL2Interval_iff.1
        φ.2.isInH2Interval.isInH1Interval.isInL2Interval).toLp φ.1 : CrossSectionL2),
        norm_nonneg φ]

/-- Almost-everywhere evaluation formula for `h2ZeroToCrossL2`. -/
theorem coeFn_h2ZeroToCrossL2 (φ : H2ZeroComplex) :
    (h2ZeroToCrossL2 φ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] φ.1 := by
  dsimp only [h2ZeroToCrossL2]
  exact (TauCeti.isInL2Interval_iff.1
    φ.2.isInH2Interval.isInH1Interval.isInL2Interval).coeFn_toLp

private def crossL2OfMemLp {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) : CrossSectionL2 :=
  (TauCeti.isInL2Interval_iff.1 hf).toLp f

private lemma coeFn_crossL2OfMemLp {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    (crossL2OfMemLp hf : ℝ → ℂ) =ᵐ[μY] f :=
  (TauCeti.isInL2Interval_iff.1 hf).coeFn_toLp

private lemma norm_sq_smul_crossL2 (c : ℂ) (F : CrossSectionL2) :
    ‖c • F‖ ^ 2 = ‖c‖ ^ 2 * ‖F‖ ^ 2 := by
  rw [norm_smul, mul_pow]

private lemma norm_sq_crossL2OfMemLp {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    ‖crossL2OfMemLp hf‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 := by
  rw [crossSectionL2_norm_sq, intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_crossL2OfMemLp hf] with y hy
  rw [hy]

private lemma intervalIntegrable_norm_sq {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    IntervalIntegrable (fun y ↦ ‖f y‖ ^ 2) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one).2
    (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1 hf).2

/-- Modal `H¹`-velocity energy of a clamped stream-function mode `φ ∈ H₀²(-1, 1; ℂ)` at
horizontal frequency `ξ : ℝ`. -/
def streamModeEnergy (ξ : ℝ) (φ : H2ZeroComplex) : ℝ :=
  ∫ y in (-1 : ℝ)..1,
    (‖deriv (deriv φ.1) y‖ ^ 2 + (1 + 2 * ξ ^ 2) * ‖deriv φ.1 y‖ ^ 2 +
      (ξ ^ 2 + ξ ^ 4) * ‖φ.1 y‖ ^ 2)

/-- Definitional expansion of `streamModeEnergy`. -/
theorem streamModeEnergy_def (ξ : ℝ) (φ : H2ZeroComplex) :
    streamModeEnergy ξ φ = ∫ y in (-1 : ℝ)..1,
      (‖deriv (deriv φ.1) y‖ ^ 2 + (1 + 2 * ξ ^ 2) * ‖deriv φ.1 y‖ ^ 2 +
        (ξ ^ 2 + ξ ^ 4) * ‖φ.1 y‖ ^ 2) := rfl

/-- Nonnegativity of `streamModeEnergy`. -/
theorem streamModeEnergy_nonneg (ξ : ℝ) (φ : H2ZeroComplex) : 0 ≤ streamModeEnergy ξ φ :=
  intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity

private lemma streamModeEnergy_eq_sum (ξ : ℝ) (φ : H2ZeroComplex) :
    streamModeEnergy ξ φ =
      (∫ y in (-1 : ℝ)..1, ‖deriv (deriv φ.1) y‖ ^ 2) +
      (1 + 2 * ξ ^ 2) * (∫ y in (-1 : ℝ)..1, ‖deriv φ.1 y‖ ^ 2) +
      (ξ ^ 2 + ξ ^ 4) * ∫ y in (-1 : ℝ)..1, ‖φ.1 y‖ ^ 2 := by
  have h2 := intervalIntegrable_norm_sq φ.2.isInH2Interval.isInL2Interval_deriv2
  have h1 := intervalIntegrable_norm_sq
    (TauCeti.isInL2Interval_iff.2 φ.2.isInH2Interval.isInH1Interval.memLp_deriv)
  have h0 := intervalIntegrable_norm_sq φ.2.isInH2Interval.isInH1Interval.isInL2Interval
  rw [streamModeEnergy_def,
    intervalIntegral.integral_add (h2.add (h1.const_mul _)) (h0.const_mul _),
    intervalIntegral.integral_add h2 (h1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma memLp_of_aestronglyMeasurable_bound {F : ℝ → CrossSectionL2}
    (hF : AEStronglyMeasurable F volume) {g : ℝ → ℝ} (hg : Integrable g volume)
    (hbd : ∀ᵐ ξ : ℝ ∂volume, ‖F ξ‖ ^ 2 ≤ g ξ) :
    MemLp F 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm hF).2 (hg.mono' (hF.norm.pow 2) ?_)
  filter_upwards [hbd] with ξ hξ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hξ

private lemma aestronglyMeasurable_smul_poly (p : ℝ → ℂ) (hp : Continuous p)
    {F : ℝ → CrossSectionL2} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (fun ξ : ℝ ↦ p ξ • F ξ) volume :=
  hp.aestronglyMeasurable.smul hF

private lemma conjCrossL2_smul_c (z : ℂ) (g : CrossSectionL2) :
    conjCrossL2 (z • g) = star z • conjCrossL2 g := by
  apply Lp.ext
  filter_upwards [coeFn_conjCrossL2 (z • g), Lp.coeFn_smul z g,
    Lp.coeFn_smul (star z) (conjCrossL2 g), coeFn_conjCrossL2 g] with y h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul, star_mul']

private lemma conjCrossL2_smul_ae {c : ℝ → ℂ} (hc : ∀ ξ : ℝ, star (c (-ξ)) = c ξ)
    {F G : Lp (α := ℝ) CrossSectionL2 2 volume}
    (hconjF : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (F (-ξ)) = F ξ)
    (hG : ∀ᵐ ξ : ℝ ∂volume, G ξ = c ξ • F ξ) :
    ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (G (-ξ)) = G ξ := by
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) * ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
  have hG_neg : ∀ᵐ ξ : ℝ ∂volume, G (-ξ) = c (-ξ) • F (-ξ) := by
    filter_upwards [hqmp.ae_eq_comp hG] with ξ hξ
    simpa only [Function.comp_apply, neg_one_mul] using hξ
  filter_upwards [hconjF, hG, hG_neg] with ξ h1 h2 h3
  rw [h3, h2, conjCrossL2_smul_c, hc ξ, h1]

private lemma lp_neg_apply_ae {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ∀ᵐ ξ : α ∂μ, (-f : Lp E 2 μ) ξ = -(f ξ) := by
  filter_upwards [Lp.coeFn_neg f] with ξ hξ
  exact hξ

private lemma h1Zero_of_derivWithin_h2Zero (φ : H2ZeroComplex) :
    ∃ w : H1ZeroComplex, w.1 =ᵐ[μY] deriv φ.1 := by
  classical
  let wFun : ℝ → ℂ := fun y ↦ if y ∈ I1 then derivWithin φ.1 I1 y else 0
  have heq : EqOn (derivWithin φ.1 I1) wFun I1 := fun y hy ↦ by simp only [wFun, hy, ↓reduceIte]
  obtain ⟨hcu, u', hwd, hlp⟩ := TauCeti.isInH1Interval_iff.1 φ.2.isInH2Interval.2
  have hloc : derivWithin φ.1 I1 =ᵐ[μY] wFun := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ heq (Ioo_subset_Icc_self hy)
  have hw_h1 : TauCeti.IsInH1Interval (-1) 1 wFun :=
    TauCeti.isInH1Interval_iff.2 ⟨hcu.congr heq.symm, u', hwd.congr_ae hloc, hlp⟩
  have hw_h1z : TauCeti.IsInH1ZeroInterval (-1) 1 wFun :=
    TauCeti.isInH1ZeroInterval_iff.2 ⟨hw_h1,
      by simp only [wFun, show (-1 : ℝ) ∈ I1 from ⟨le_rfl, neg_one_le_one⟩, ↓reduceIte,
        φ.2.2.2.2.1],
      by simp only [wFun, show (1 : ℝ) ∈ I1 from ⟨neg_one_le_one, le_rfl⟩, ↓reduceIte,
        φ.2.2.2.2.2]⟩
  refine ⟨⟨wFun, hw_h1z, fun y hy ↦ by simp only [wFun, hy, ↓reduceIte]⟩, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ by
    change wFun y = deriv φ.1 y
    rw [← heq (Ioo_subset_Icc_self hy)]
    exact derivWithin_of_mem_nhds
      (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)

private lemma derivWithin_I1_eq_deriv_ae (u : ℝ → ℂ) :
    derivWithin u I1 =ᵐ[μY] deriv u := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ derivWithin_of_mem_nhds
    (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)

private lemma deriv_derivWithin_I1_eq_deriv2_ae (u : ℝ → ℂ) :
    deriv (derivWithin u I1) =ᵐ[μY] deriv (deriv u) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
      derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)

private lemma ae_deriv_smul_const {c : ℂ} {u : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u) :
    deriv (c • u) =ᵐ[μY] fun y ↦ c * deriv u y := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one] with y hu' hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
  exact ((hu' hI).const_smul c).deriv

private lemma crossL2_smul_ae {c : ℂ} {F : CrossSectionL2} {f : ℝ → ℂ}
    (hF : (F : ℝ → ℂ) =ᵐ[μY] f) :
    ((c • F : CrossSectionL2) : ℝ → ℂ) =ᵐ[μY] fun y ↦ c * f y := by
  filter_upwards [Lp.coeFn_smul c F, hF] with y h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]

private lemma intervalIntegral_norm_sq_h2ZeroToCrossL2 (φ : H2ZeroComplex) :
    ‖h2ZeroToCrossL2 φ‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖φ.1 y‖ ^ 2 := by
  rw [crossSectionL2_norm_sq, intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_h2ZeroToCrossL2 φ] with y hy
  rw [hy]

/-- **Converse stream-function / mode reconstruction in `StripH1Solenoidal`**: every measurable,
conjugate-symmetric family `φ : ℝ → H2ZeroComplex` with finite integrated `streamModeEnergy`
reconstructs a global solenoidal velocity field `v = (∂_y ψ, -∂_x ψ) ∈ StripH1Solenoidal` with
`‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = ∫ ξ, streamModeEnergy ξ (φ ξ)`. -/
theorem exists_stripH1Solenoidal_of_streamModes (φ : ℝ → H2ZeroComplex)
    (hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ h2ZeroToCrossL2 (φ ξ)) volume)
    (hconj : ∀ᵐ ξ : ℝ ∂volume,
      conjCrossL2 (h2ZeroToCrossL2 (φ (-ξ))) = h2ZeroToCrossL2 (φ ξ))
    (hint : Integrable (fun ξ : ℝ ↦ streamModeEnergy ξ (φ ξ)) volume) :
    ∃ v : StripH1Solenoidal,
      (∀ᵐ ξ : ℝ ∂volume,
        (stripRealFourierLI (Wkp.value 1 (v.1 0)) ξ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          deriv (φ ξ).1) ∧
      (∀ᵐ ξ : ℝ ∂volume,
        (stripRealFourierLI (Wkp.value 1 (v.1 1)) ξ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          fun y ↦ -(Complex.I * (ξ : ℂ)) * (φ ξ).1 y) ∧
      ‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2 = ∫ ξ : ℝ, streamModeEnergy ξ (φ ξ) := by
  let F₀ : ℝ → CrossSectionL2 := fun ξ ↦ h2ZeroToCrossL2 (φ ξ)
  let F₁ : ℝ → CrossSectionL2 := fun ξ ↦
    crossL2OfMemLp (TauCeti.isInL2Interval_iff.2
      (φ ξ).2.isInH2Interval.isInH1Interval.memLp_deriv)
  let F₂ : ℝ → CrossSectionL2 := fun ξ ↦ h2ZeroToL2 (φ ξ)
  have hF₁_meas : AEStronglyMeasurable F₁ volume := by
    refine aestronglyMeasurable_deriv_crossSectionL2 hmeas (.of_forall fun ξ ↦ ?_)
    exact ⟨(φ ξ).1, (φ ξ).2.isInH2Interval.isInH1Interval,
      (coeFn_h2ZeroToCrossL2 (φ ξ)).symm, (coeFn_crossL2OfMemLp _).symm⟩
  have hF₂_meas : AEStronglyMeasurable F₂ volume := by
    refine aestronglyMeasurable_deriv_crossSectionL2 hF₁_meas (.of_forall fun ξ ↦ ?_)
    refine ⟨derivWithin (φ ξ).1 I1, (φ ξ).2.isInH2Interval.isInH1Interval_derivWithin,
      (derivWithin_I1_eq_deriv_ae (φ ξ).1).trans (coeFn_crossL2OfMemLp _).symm,
      (deriv_derivWithin_I1_eq_deriv2_ae (φ ξ).1).trans ?_⟩
    exact (TauCeti.isInL2Interval_iff.1
      (φ ξ).2.isInH2Interval.isInL2Interval_deriv2).coeFn_toLp.symm
  have hF₁x_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) • F₁ ξ) volume :=
    aestronglyMeasurable_smul_poly (fun ξ ↦ Complex.I * (ξ : ℂ))
      (continuous_const.mul Complex.continuous_ofReal) hF₁_meas
  have hG₀_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ (-(Complex.I * (ξ : ℂ))) • F₀ ξ) volume :=
    aestronglyMeasurable_smul_poly (fun ξ ↦ -(Complex.I * (ξ : ℂ)))
      (continuous_const.mul Complex.continuous_ofReal).neg hmeas
  have hG₀x_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ ((ξ : ℂ) ^ 2) • F₀ ξ) volume :=
    aestronglyMeasurable_smul_poly (fun ξ ↦ (ξ : ℂ) ^ 2)
      (Complex.continuous_ofReal.pow 2) hmeas
  have h_nn (ξ : ℝ) :
      0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (φ ξ).1) y‖ ^ 2 ∧
      0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (φ ξ).1 y‖ ^ 2 ∧
      0 ≤ ∫ y in (-1 : ℝ)..1, ‖(φ ξ).1 y‖ ^ 2 :=
    ⟨intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _,
     intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _,
     intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _⟩
  have hF₁_bd : ∀ᵐ ξ : ℝ ∂volume, ‖F₁ ξ‖ ^ 2 ≤ streamModeEnergy ξ (φ ξ) :=
    .of_forall fun ξ ↦ by
      rw [norm_sq_crossL2OfMemLp, streamModeEnergy_eq_sum]
      obtain ⟨h1, h2, h3⟩ := h_nn ξ
      nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2)]
  have hF₂_bd : ∀ᵐ ξ : ℝ ∂volume, ‖F₂ ξ‖ ^ 2 ≤ streamModeEnergy ξ (φ ξ) :=
    .of_forall fun ξ ↦ by
      rw [show ‖F₂ ξ‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (φ ξ).1) y‖ ^ 2 from
        h2ZeroComplex_norm_sq_apply (φ ξ), streamModeEnergy_eq_sum]
      obtain ⟨h1, h2, h3⟩ := h_nn ξ
      nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2)]
  have hF₁x_bd : ∀ᵐ ξ : ℝ ∂volume,
      ‖(Complex.I * (ξ : ℂ)) • F₁ ξ‖ ^ 2 ≤ streamModeEnergy ξ (φ ξ) :=
    .of_forall fun ξ ↦ by
      rw [norm_sq_smul_crossL2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, norm_sq_crossL2OfMemLp, streamModeEnergy_eq_sum]
      obtain ⟨h1, h2, h3⟩ := h_nn ξ
      nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2)]
  have hG₀_bd : ∀ᵐ ξ : ℝ ∂volume,
      ‖(-(Complex.I * (ξ : ℂ))) • F₀ ξ‖ ^ 2 ≤ streamModeEnergy ξ (φ ξ) :=
    .of_forall fun ξ ↦ by
      rw [norm_sq_smul_crossL2, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, intervalIntegral_norm_sq_h2ZeroToCrossL2, streamModeEnergy_eq_sum]
      obtain ⟨h1, h2, h3⟩ := h_nn ξ
      nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2)]
  have hG₀x_bd : ∀ᵐ ξ : ℝ ∂volume,
      ‖((ξ : ℂ) ^ 2) • F₀ ξ‖ ^ 2 ≤ streamModeEnergy ξ (φ ξ) :=
    .of_forall fun ξ ↦ by
      rw [norm_sq_smul_crossL2, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        show (|ξ| ^ 2) ^ 2 = ξ ^ 4 from by rw [sq_abs]; ring,
        intervalIntegral_norm_sq_h2ZeroToCrossL2, streamModeEnergy_eq_sum]
      obtain ⟨h1, h2, h3⟩ := h_nn ξ
      nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2)]
  have hmF₁ := memLp_of_aestronglyMeasurable_bound hF₁_meas hint hF₁_bd
  have hmF₁x := memLp_of_aestronglyMeasurable_bound hF₁x_meas hint hF₁x_bd
  have hmF₂ := memLp_of_aestronglyMeasurable_bound hF₂_meas hint hF₂_bd
  have hmG₀ := memLp_of_aestronglyMeasurable_bound hG₀_meas hint hG₀_bd
  have hmG₀x := memLp_of_aestronglyMeasurable_bound hG₀x_meas hint hG₀x_bd
  let lpF₁ := hmF₁.toLp F₁
  let lpF₁x := hmF₁x.toLp (fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) • F₁ ξ)
  let lpF₂ := hmF₂.toLp F₂
  let lpG₀ := hmG₀.toLp (fun ξ : ℝ ↦ (-(Complex.I * (ξ : ℂ))) • F₀ ξ)
  let lpG₀x := hmG₀x.toLp (fun ξ : ℝ ↦ ((ξ : ℂ) ^ 2) • F₀ ξ)
  let lpG₁ := -lpF₁x
  have hF₁x_ae : ∀ᵐ ξ : ℝ ∂volume, lpF₁x ξ = (Complex.I * (ξ : ℂ)) • lpF₁ ξ := by
    filter_upwards [hmF₁x.coeFn_toLp, hmF₁.coeFn_toLp] with ξ h1 h2
    rw [h1, h2]
  have hG₀x_ae : ∀ᵐ ξ : ℝ ∂volume, lpG₀x ξ = (Complex.I * (ξ : ℂ)) • lpG₀ ξ := by
    filter_upwards [hmG₀x.coeFn_toLp, hmG₀.coeFn_toLp] with ξ h1 h2
    rw [h1, h2, smul_smul]; congr 1
    calc (ξ : ℂ) ^ 2 = -(Complex.I ^ 2 * (ξ : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
      _ = (Complex.I * (ξ : ℂ)) * -(Complex.I * (ξ : ℂ)) := by ring
  have hconjF₁ : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (lpF₁ (-ξ)) = lpF₁ ξ := by
    have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) * ξ) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
    filter_upwards [hmF₁.coeFn_toLp, hqmp.ae_eq_comp hmF₁.coeFn_toLp, hconj] with ξ h1 h2 hFc
    have h2' : lpF₁ (-ξ) = F₁ (-ξ) := by simpa only [Function.comp_apply, neg_one_mul] using h2
    apply Lp.ext
    have hstar_w : (fun y ↦ star ((φ (-ξ)).1 y)) =ᵐ[μY] (φ ξ).1 := by
      filter_upwards [coeFn_h2ZeroToCrossL2 (φ (-ξ)), coeFn_conjCrossL2 (F₀ (-ξ)),
        Lp.ext_iff.1 hFc, coeFn_h2ZeroToCrossL2 (φ ξ)] with y ha hb hc hd
      rw [← ha, ← hb, hc, hd]
    have hc₀ := (TauCeti.isInH1Interval_iff.1 (φ (-ξ)).2.isInH2Interval.1.star).1
    have hc₁ := (TauCeti.isInH1Interval_iff.1 (φ ξ).2.isInH2Interval.1).1
    have heq_Icc : EqOn (fun y ↦ star ((φ (-ξ)).1 y)) (φ ξ).1 I1 := by
      have hst := hstar_w
      dsimp only [μY] at hst
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hst
      exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num) hst hc₀ hc₁
    have hd_eq : deriv (fun y ↦ star ((φ (-ξ)).1 y)) =ᵐ[μY] deriv (φ ξ).1 := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
          heq_Icc (Ioo_subset_Icc_self ht)
    have h0' : (fun y ↦ star (deriv (φ (-ξ)).1 y)) =ᵐ[μY]
        deriv (fun y ↦ star ((φ (-ξ)).1 y)) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [(φ (-ξ)).2.isInH2Interval.1.ae_hasDerivAt neg_one_le_one] with y hu' hy
      have hI : y ∈ uIoc (-1 : ℝ) 1 := by
        rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
      exact (by simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        Complex.star_def] using
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y (hu' hI) :
        HasDerivAt (fun t ↦ star ((φ (-ξ)).1 t)) (star (deriv (φ (-ξ)).1 y)) y).deriv.symm
    filter_upwards [coeFn_conjCrossL2 (lpF₁ (-ξ)), Lp.ext_iff.1 h2',
      coeFn_crossL2OfMemLp
        (TauCeti.isInL2Interval_iff.2 (φ (-ξ)).2.isInH2Interval.isInH1Interval.memLp_deriv),
      h0'.trans hd_eq,
      coeFn_crossL2OfMemLp
        (TauCeti.isInL2Interval_iff.2 (φ ξ).2.isInH2Interval.isInH1Interval.memLp_deriv),
      Lp.ext_iff.1 h1] with y ha h2y hb hd he hf
    rw [ha, h2y, hb, hd, ← he, hf]
  have hconjG₀ : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (lpG₀ (-ξ)) = lpG₀ ξ := by
    have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) * ξ) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
    filter_upwards [hmG₀.coeFn_toLp, hqmp.ae_eq_comp hmG₀.coeFn_toLp, hconj] with ξ h1 h2 hFc
    have h2' : lpG₀ (-ξ) = (-(Complex.I * ((-ξ : ℝ) : ℂ))) • F₀ (-ξ) := by
      simpa only [Function.comp_apply, neg_one_mul] using h2
    rw [h2', h1, conjCrossL2_smul_c, show star (-(Complex.I * ((-ξ : ℝ) : ℂ))) =
        -(Complex.I * (ξ : ℂ)) by simp, hFc]
  have h_h1_v0 : ∀ᵐ ξ : ℝ ∂volume, ∃ w : ℝ → ℂ, TauCeti.IsInH1Interval (-1) 1 w ∧
      w =ᵐ[μY] (lpF₁ ξ : ℝ → ℂ) ∧ deriv w =ᵐ[μY] (lpF₂ ξ : ℝ → ℂ) := by
    filter_upwards [hmF₁.coeFn_toLp, hmF₂.coeFn_toLp] with ξ h1 h2
    refine ⟨derivWithin (φ ξ).1 I1, (φ ξ).2.isInH2Interval.isInH1Interval_derivWithin,
      (derivWithin_I1_eq_deriv_ae (φ ξ).1).trans
        ((coeFn_crossL2OfMemLp (TauCeti.isInL2Interval_iff.2
          (φ ξ).2.isInH2Interval.isInH1Interval.memLp_deriv)).symm.trans (Lp.ext_iff.1 h1.symm)),
      (deriv_derivWithin_I1_eq_deriv2_ae (φ ξ).1).trans ?_⟩
    exact ((TauCeti.isInL2Interval_iff.1
      (φ ξ).2.isInH2Interval.isInL2Interval_deriv2).coeFn_toLp.symm).trans (Lp.ext_iff.1 h2.symm)
  have h_h1_v1 : ∀ᵐ ξ : ℝ ∂volume, ∃ w : ℝ → ℂ, TauCeti.IsInH1Interval (-1) 1 w ∧
      w =ᵐ[μY] (lpG₀ ξ : ℝ → ℂ) ∧ deriv w =ᵐ[μY] (lpG₁ ξ : ℝ → ℂ) := by
    filter_upwards [hmG₀.coeFn_toLp, lp_neg_apply_ae lpF₁x, hmF₁x.coeFn_toLp]
      with ξ h1 h2 h3
    refine ⟨(-(Complex.I * (ξ : ℂ))) • (φ ξ).1,
      (φ ξ).2.isInH2Interval.isInH1Interval.const_smul _, ?_, ?_⟩
    · rw [h1]
      exact (crossL2_smul_ae (coeFn_h2ZeroToCrossL2 (φ ξ))).symm
    · have hneg_fn : (lpG₁ ξ : ℝ → ℂ) =ᵐ[μY]
          fun y ↦ -((Complex.I * (ξ : ℂ)) * (F₁ ξ : ℝ → ℂ) y) := by
        have hlp : lpG₁ ξ = -((Complex.I * (ξ : ℂ)) • F₁ ξ) := h2.trans (congrArg Neg.neg h3)
        rw [hlp]
        filter_upwards [Lp.coeFn_neg ((Complex.I * (ξ : ℂ)) • F₁ ξ),
          Lp.coeFn_smul (Complex.I * (ξ : ℂ)) (F₁ ξ)] with y hy1 hy2
        rw [hy1, Pi.neg_apply, hy2, Pi.smul_apply, smul_eq_mul]
      filter_upwards [ae_deriv_smul_const (φ ξ).2.isInH2Interval.isInH1Interval,
        hneg_fn, coeFn_crossL2OfMemLp (TauCeti.isInL2Interval_iff.2
          (φ ξ).2.isInH2Interval.isInH1Interval.memLp_deriv)] with y hy1 hy2 hy3
      rw [hy1, hy2, hy3]; ring
  obtain ⟨v₀, hv₀_val, hv₀_x, hv₀_y, hv₀_norm⟩ :=
    exists_wkp1_of_fourierModes_h1 lpF₁ lpF₁x lpF₂ hconjF₁ hF₁x_ae h_h1_v0
  obtain ⟨v₁, hv₁_val, hv₁_x, hv₁_y, hv₁_norm⟩ :=
    exists_wkp1_of_fourierModes_h1 lpG₀ lpG₀x lpG₁ hconjG₀ hG₀x_ae h_h1_v1
  have hv₀_zero : v₀ ∈ wkp0Submodule volume channelStrip 2 1 := by
    refine mem_wkp0Strip_of_h1Zero_fourier v₀ ?_
    have hfv₀ := stripRealFourierLI_realInvStripFourier lpF₁ hconjF₁
    filter_upwards [hmF₁.coeFn_toLp] with ξ hξ
    obtain ⟨w, hw_ae⟩ := h1Zero_of_derivWithin_h2Zero (φ ξ)
    refine ⟨w, hw_ae.trans ?_⟩
    rw [hv₀_val, hfv₀, hξ]
    exact (coeFn_crossL2OfMemLp _).symm
  have hv₁_zero : v₁ ∈ wkp0Submodule volume channelStrip 2 1 := by
    refine mem_wkp0Strip_of_h1Zero_fourier v₁ ?_
    have hfv₁ := stripRealFourierLI_realInvStripFourier lpG₀ hconjG₀
    filter_upwards [hmG₀.coeFn_toLp] with ξ hξ
    let w : H1ZeroComplex := h2ZeroToH1ZeroL ((-(Complex.I * (ξ : ℂ))) • φ ξ)
    refine ⟨w, ?_⟩
    have hw_ae : (w.1 : ℝ → ℂ) =ᵐ[μY] (lpG₀ ξ : ℝ → ℂ) := by
      rw [hξ]
      exact (crossL2_smul_ae (coeFn_h2ZeroToCrossL2 (φ ξ))).symm
    refine hw_ae.trans ?_
    rw [hv₁_val, hfv₁]
  have hdiv0 : weakDivL ![v₀, v₁] = 0 := by
    rw [weakDivL_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, hv₀_x, hv₁_y]
    apply Wkp.ext 0
    apply stripRealFourierLI.injective
    have hconjFx := conjCrossL2_smul_ae (fun ξ ↦ by simp) hconjF₁ hF₁x_ae
    have hconjG₁ : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (lpG₁ (-ξ)) = lpG₁ ξ := by
      have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) * ξ) volume volume :=
        Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
      filter_upwards [lp_neg_apply_ae lpF₁x,
        hqmp.ae_eq_comp (lp_neg_apply_ae lpF₁x), hconjFx] with ξ h1 h2 h3
      have h2' : lpG₁ (-ξ) = -(lpF₁x (-ξ)) := by
        change (-lpF₁x : Lp CrossSectionL2 2 volume) (-ξ) =
          -((lpF₁x : Lp CrossSectionL2 2 volume) (-ξ))
        simpa only [Function.comp_apply, neg_one_mul] using h2
      rw [h2', map_neg, h3, h1]
    rw [Wkp.value_zero, Wkp.value_zero, map_add, map_zero,
      stripRealFourierLI_realInvStripFourier lpF₁x hconjFx,
      stripRealFourierLI_realInvStripFourier lpG₁ hconjG₁, add_neg_cancel]
  refine ⟨⟨![v₀, v₁], mem_stripH1Solenoidal_iff.2 ⟨fun i ↦ by fin_cases i <;> assumption, hdiv0⟩⟩,
    ?_, ?_, ?_⟩
  · have hfv₀ := stripRealFourierLI_realInvStripFourier lpF₁ hconjF₁
    filter_upwards [hmF₁.coeFn_toLp] with ξ hξ
    rw [Matrix.cons_val_zero, hv₀_val, hfv₀, hξ]
    exact coeFn_crossL2OfMemLp _
  · have hfv₁ := stripRealFourierLI_realInvStripFourier lpG₀ hconjG₀
    filter_upwards [hmG₀.coeFn_toLp] with ξ hξ
    rw [Matrix.cons_val_one, Matrix.cons_val_zero, hv₁_val, hfv₁, hξ]
    exact crossL2_smul_ae (coeFn_h2ZeroToCrossL2 (φ ξ))
  · change ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 = ∫ ξ : ℝ, streamModeEnergy ξ (φ ξ)
    have hnorm_G₁ : ‖lpG₁‖ ^ 2 = ‖lpF₁x‖ ^ 2 := by rw [norm_neg]
    rw [hv₀_norm, hv₁_norm, hnorm_G₁, lp_norm_sq_eq_integral', lp_norm_sq_eq_integral',
      lp_norm_sq_eq_integral', lp_norm_sq_eq_integral', lp_norm_sq_eq_integral']
    have hi1 := (Lp.memLp lpF₁).integrable_norm_pow two_ne_zero
    have hi2 := (Lp.memLp lpF₁x).integrable_norm_pow two_ne_zero
    have hi3 := (Lp.memLp lpF₂).integrable_norm_pow two_ne_zero
    have hi4 := (Lp.memLp lpG₀).integrable_norm_pow two_ne_zero
    have hi5 := (Lp.memLp lpG₀x).integrable_norm_pow two_ne_zero
    have hsum :
        (∫ ξ, ‖lpF₁ ξ‖ ^ 2) + (∫ ξ, ‖lpF₁x ξ‖ ^ 2) + (∫ ξ, ‖lpF₂ ξ‖ ^ 2) +
          ((∫ ξ, ‖lpG₀ ξ‖ ^ 2) + (∫ ξ, ‖lpG₀x ξ‖ ^ 2) + (∫ ξ, ‖lpF₁x ξ‖ ^ 2)) =
        ∫ ξ : ℝ, (‖lpF₁ ξ‖ ^ 2 + 2 * ‖lpF₁x ξ‖ ^ 2 + ‖lpF₂ ξ‖ ^ 2 +
          ‖lpG₀ ξ‖ ^ 2 + ‖lpG₀x ξ‖ ^ 2) := by
      have ha12 : Integrable (fun ξ : ℝ ↦ ‖lpF₁ ξ‖ ^ 2 + 2 * ‖lpF₁x ξ‖ ^ 2) volume :=
        hi1.add (hi2.const_mul 2)
      have ha123 : Integrable (fun ξ : ℝ ↦
          (‖lpF₁ ξ‖ ^ 2 + 2 * ‖lpF₁x ξ‖ ^ 2) + ‖lpF₂ ξ‖ ^ 2) volume := ha12.add hi3
      have ha1234 : Integrable (fun ξ : ℝ ↦
          ((‖lpF₁ ξ‖ ^ 2 + 2 * ‖lpF₁x ξ‖ ^ 2) + ‖lpF₂ ξ‖ ^ 2) + ‖lpG₀ ξ‖ ^ 2) volume :=
        ha123.add hi4
      symm
      rw [integral_add ha1234 hi5, integral_add ha123 hi4, integral_add ha12 hi3,
        integral_add hi1 (hi2.const_mul 2), MeasureTheory.integral_const_mul]
      ring
    rw [hsum]
    refine integral_congr_ae ?_
    filter_upwards [hmF₁.coeFn_toLp, hmF₁x.coeFn_toLp, hmF₂.coeFn_toLp, hmG₀.coeFn_toLp,
      hmG₀x.coeFn_toLp] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, norm_sq_crossL2OfMemLp, norm_sq_smul_crossL2, norm_sq_crossL2OfMemLp,
      norm_sq_smul_crossL2, norm_sq_smul_crossL2, intervalIntegral_norm_sq_h2ZeroToCrossL2,
      show ‖(F₂ ξ : CrossSectionL2)‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (φ ξ).1) y‖ ^ 2 from
        h2ZeroComplex_norm_sq_apply (φ ξ),
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show (|ξ| ^ 2) ^ 2 = ξ ^ 4 from by rw [sq_abs]; ring,
      streamModeEnergy_eq_sum]
    ring

private lemma deriv_h1_eq_ae_of_eq_ae {u v : ℝ → ℂ}
    (hu : TauCeti.IsInH1Interval (-1) 1 u) (hv : TauCeti.IsInH1Interval (-1) 1 v)
    (hae : u =ᵐ[μY] v) : deriv u =ᵐ[μY] deriv v := by
  have heq : EqOn u v I1 := by
    have hst := hae
    dsimp only [μY] at hst
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hst
    exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num) hst hu.continuousOn hv.continuousOn
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ heq (Ioo_subset_Icc_self ht)

private lemma streamModeEnergy_of_fourier_ae {ξ : ℝ} {φ : H2ZeroComplex}
    {g0 g0x g0y g1 g1x g1y : CrossSectionL2}
    (h0 : deriv φ.1 =ᵐ[μY] (g0 : ℝ → ℂ))
    (h0y : deriv (deriv φ.1) =ᵐ[μY] (g0y : ℝ → ℂ))
    (h1 : (fun y ↦ -(Complex.I * (ξ : ℂ)) * φ.1 y) =ᵐ[μY] (g1 : ℝ → ℂ))
    (h1y : (fun y ↦ -(Complex.I * (ξ : ℂ)) * deriv φ.1 y) =ᵐ[μY] (g1y : ℝ → ℂ))
    (hx0 : g0x = (Complex.I * (ξ : ℂ)) • g0)
    (hx1 : g1x = (Complex.I * (ξ : ℂ)) • g1) :
    streamModeEnergy ξ φ =
      ‖g0‖ ^ 2 + ‖g0x‖ ^ 2 + ‖g0y‖ ^ 2 + ‖g1‖ ^ 2 + ‖g1x‖ ^ 2 + ‖g1y‖ ^ 2 := by
  have hnorm_eq (g : CrossSectionL2) (f : ℝ → ℂ) (hf : f =ᵐ[μY] (g : ℝ → ℂ)) :
      ‖g‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 := by
    rw [crossSectionL2_norm_sq, intervalIntegral.integral_of_le neg_one_le_one,
      intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hf.mono fun _ hy ↦ by dsimp only; rw [hy])
  have he0 := hnorm_eq _ _ h0
  have he0y := hnorm_eq _ _ h0y
  have he1 := hnorm_eq _ _ h1
  have he1y := hnorm_eq _ _ h1y
  have hex0 : ‖g0x‖ ^ 2 = ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖deriv φ.1 y‖ ^ 2 := by
    rw [hx0, norm_sq_smul_crossL2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, he0]
  have hex1 : ‖g1x‖ ^ 2 = ξ ^ 4 * ∫ y in (-1 : ℝ)..1, ‖φ.1 y‖ ^ 2 := by
    rw [hx1, norm_sq_smul_crossL2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, he1]
    have hae : (fun y ↦ ‖-(Complex.I * (ξ : ℂ)) * φ.1 y‖ ^ 2) =
        fun y ↦ ξ ^ 2 * ‖φ.1 y‖ ^ 2 := funext fun y ↦ by
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hae, intervalIntegral.integral_const_mul]
    ring
  have he1' : ‖g1‖ ^ 2 = ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖φ.1 y‖ ^ 2 := by
    rw [he1]
    have hae : (fun y ↦ ‖-(Complex.I * (ξ : ℂ)) * φ.1 y‖ ^ 2) =
        fun y ↦ ξ ^ 2 * ‖φ.1 y‖ ^ 2 := funext fun y ↦ by
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hae, intervalIntegral.integral_const_mul]
  have he1y' : ‖g1y‖ ^ 2 = ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖deriv φ.1 y‖ ^ 2 := by
    rw [he1y]
    have hae : (fun y ↦ ‖-(Complex.I * (ξ : ℂ)) * deriv φ.1 y‖ ^ 2) =
        fun y ↦ ξ ^ 2 * ‖deriv φ.1 y‖ ^ 2 := funext fun y ↦ by
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hae, intervalIntegral.integral_const_mul]
  rw [streamModeEnergy_eq_sum, he0, he0y, hex0, he1', hex1, he1y']
  ring

private lemma exists_h2Zero_of_h1Zero_div_mode {ξ : ℝ} (hξ : ξ ≠ 0)
    {g₀ g₁ : CrossSectionL2} {w₀ w₁ : H1ZeroComplex}
    (hw₀ : w₀.1 =ᵐ[μY] (g₀ : ℝ → ℂ))
    (hw₁ : w₁.1 =ᵐ[μY] (g₁ : ℝ → ℂ))
    (hdw₁ : deriv w₁.1 =ᵐ[μY] fun y ↦ -(Complex.I * (ξ : ℂ)) * w₀.1 y) :
    ∃ φ : H2ZeroComplex,
      deriv φ.1 =ᵐ[μY] (g₀ : ℝ → ℂ) ∧
      (fun y ↦ -(Complex.I * (ξ : ℂ)) * φ.1 y) =ᵐ[μY] (g₁ : ℝ → ℂ) ∧
      h2ZeroToCrossL2 φ = (-(Complex.I * (ξ : ℂ))⁻¹) • g₁ := by
  let g := (-(Complex.I * (ξ : ℂ))) • w₀
  have hg_ae : g.1 =ᵐ[μY] deriv w₁.1 := by
    filter_upwards [hdw₁] with y hy
    exact hy.symm
  obtain ⟨hw₁_h2, hdw₁_eq⟩ := isInH2Interval_of_deriv_ae_eq w₁.2.isInH1Interval g.2.isInH1Interval
    hg_ae
  have hw₁_h2z : IsInH2ZeroInterval w₁.1 :=
    ⟨hw₁_h2, w₁.2.left_eq_zero, w₁.2.right_eq_zero,
      (hdw₁_eq ⟨le_rfl, neg_one_le_one⟩).trans g.2.left_eq_zero,
      (hdw₁_eq ⟨neg_one_le_one, le_rfl⟩).trans g.2.right_eq_zero⟩
  let w₁H2 : H2ZeroComplex := ⟨w₁.1, hw₁_h2z, w₁.3⟩
  let c : ℂ := -(Complex.I * (ξ : ℂ))⁻¹
  have hcξ : -(Complex.I * (ξ : ℂ)) * c = 1 := by
    have hne : Complex.I * (ξ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hξ)
    simp only [c]; rw [neg_mul, mul_neg, neg_neg, mul_inv_cancel₀ hne]
  let φ : H2ZeroComplex := c • w₁H2
  refine ⟨φ, ?_, ?_, ?_⟩
  · filter_upwards [ae_deriv_smul_const w₁.2.isInH1Interval, hdw₁, hw₀] with y hy1 hy2 hy3
    change deriv (c • w₁.1) y = _ at hy1
    rw [show φ.1 = c • w₁.1 from rfl, hy1, hy2, ← mul_assoc, mul_comm c _, hcξ, one_mul, hy3]
  · filter_upwards [hw₁] with y hy
    change -(Complex.I * (ξ : ℂ)) * (c * w₁.1 y) = _
    rw [← mul_assoc, hcξ, one_mul, hy]
  · apply Lp.ext
    filter_upwards [coeFn_h2ZeroToCrossL2 φ, Lp.coeFn_smul c g₁, hw₁] with y hy1 hy2 hy3
    rw [hy1, hy2, Pi.smul_apply, smul_eq_mul, ← hy3]; rfl

private lemma stripH1Solenoidal_norm_eq_sum_fourier
    (v₀ v₁ : Wkp volume channelStrip 2 1) {E : ℝ → ℝ}
    (h_eq : E =ᵐ[volume] fun ξ : ℝ ↦
      ‖stripRealFourierLI (Wkp.value 1 v₀) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 v₀)) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partYL 0 v₀)) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 1 v₁) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 v₁)) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partYL 0 v₁)) ξ‖ ^ 2) :
    Integrable E volume ∧ ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 = ∫ ξ : ℝ, E ξ := by
  have hi_s (w : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))) :
      Integrable (fun ξ : ℝ ↦ ‖stripRealFourierLI w ξ‖ ^ 2) volume :=
    (Lp.memLp (stripRealFourierLI w)).integrable_norm_pow two_ne_zero
  have h1 := hi_s (Wkp.value 1 v₀)
  have h2 := hi_s (Wkp.value 0 (partXL 0 v₀))
  have h3 := hi_s (Wkp.value 0 (partYL 0 v₀))
  have h4 := hi_s (Wkp.value 1 v₁)
  have h5 := hi_s (Wkp.value 0 (partXL 0 v₁))
  have h6 := hi_s (Wkp.value 0 (partYL 0 v₁))
  have hnorm0 (w : Wkp volume channelStrip 2 0) :
      ‖w‖ = ‖stripRealFourierLI (Wkp.value 0 w)‖ := by
    rw [stripRealFourierLI.norm_map, Wkp.value_zero]
  have ha12 : Integrable (fun ξ : ℝ ↦
      ‖stripRealFourierLI (Wkp.value 1 v₀) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 v₀)) ξ‖ ^ 2) volume := h1.add h2
  have ha123 : Integrable (fun ξ : ℝ ↦
      (‖stripRealFourierLI (Wkp.value 1 v₀) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 v₀)) ξ‖ ^ 2) +
      ‖stripRealFourierLI (Wkp.value 0 (partYL 0 v₀)) ξ‖ ^ 2) volume := ha12.add h3
  have ha1234 : Integrable (fun ξ : ℝ ↦
      ((‖stripRealFourierLI (Wkp.value 1 v₀) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 v₀)) ξ‖ ^ 2) +
      ‖stripRealFourierLI (Wkp.value 0 (partYL 0 v₀)) ξ‖ ^ 2) +
      ‖stripRealFourierLI (Wkp.value 1 v₁) ξ‖ ^ 2) volume := ha123.add h4
  have ha12345 : Integrable (fun ξ : ℝ ↦
      (((‖stripRealFourierLI (Wkp.value 1 v₀) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 v₀)) ξ‖ ^ 2) +
      ‖stripRealFourierLI (Wkp.value 0 (partYL 0 v₀)) ξ‖ ^ 2) +
      ‖stripRealFourierLI (Wkp.value 1 v₁) ξ‖ ^ 2) +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 v₁)) ξ‖ ^ 2) volume := ha1234.add h5
  refine ⟨(ha12345.add h6).congr h_eq.symm, ?_⟩
  rw [norm_sq_wkp1_eq_sum v₀, norm_sq_wkp1_eq_sum v₁,
    ← stripRealFourierLI.norm_map (Wkp.value 1 v₀),
    hnorm0 (partXL 0 v₀), hnorm0 (partYL 0 v₀),
    ← stripRealFourierLI.norm_map (Wkp.value 1 v₁),
    hnorm0 (partXL 0 v₁), hnorm0 (partYL 0 v₁),
    lp_norm_sq_eq_integral', lp_norm_sq_eq_integral', lp_norm_sq_eq_integral',
    lp_norm_sq_eq_integral', lp_norm_sq_eq_integral', lp_norm_sq_eq_integral']
  rw [integral_congr_ae h_eq, integral_add ha12345 h6, integral_add ha1234 h5,
    integral_add ha123 h4, integral_add ha12 h3, integral_add h1 h2]
  ring

private def streamModePred (v : StripH1Solenoidal) (ξ : ℝ) : Prop :=
  ∃ φ : H2ZeroComplex,
    deriv φ.1 =ᵐ[μY] (stripRealFourierLI (Wkp.value 1 (v.1 0)) ξ : ℝ → ℂ) ∧
    (fun y ↦ -(Complex.I * (ξ : ℂ)) * φ.1 y) =ᵐ[μY]
      (stripRealFourierLI (Wkp.value 1 (v.1 1)) ξ : ℝ → ℂ) ∧
    h2ZeroToCrossL2 φ = (-(Complex.I * (ξ : ℂ))⁻¹) • stripRealFourierLI (Wkp.value 1 (v.1 1)) ξ

private noncomputable def streamModeOfH1Sol (v : StripH1Solenoidal) (ξ : ℝ) : H2ZeroComplex := by
  classical
  exact if h : streamModePred v ξ then Classical.choose h else 0

private lemma streamModeOfH1Sol_props (v : StripH1Solenoidal) :
    let φ := streamModeOfH1Sol v
    ∀ᵐ ξ : ℝ ∂volume,
      deriv (φ ξ).1 =ᵐ[μY] (stripRealFourierLI (Wkp.value 1 (v.1 0)) ξ : ℝ → ℂ) ∧
      deriv (deriv (φ ξ).1) =ᵐ[μY]
        (stripRealFourierLI (Wkp.value 0 (partYL 0 (v.1 0))) ξ : ℝ → ℂ) ∧
      (fun y ↦ -(Complex.I * (ξ : ℂ)) * (φ ξ).1 y) =ᵐ[μY]
        (stripRealFourierLI (Wkp.value 1 (v.1 1)) ξ : ℝ → ℂ) ∧
      (fun y ↦ -(Complex.I * (ξ : ℂ)) * deriv (φ ξ).1 y) =ᵐ[μY]
        (stripRealFourierLI (Wkp.value 0 (partYL 0 (v.1 1))) ξ : ℝ → ℂ) ∧
      h2ZeroToCrossL2 (φ ξ) =
        (-(Complex.I * (ξ : ℂ))⁻¹) • stripRealFourierLI (Wkp.value 1 (v.1 1)) ξ := by
  classical
  obtain ⟨hv_mem, hdiv⟩ := mem_stripH1Solenoidal_iff.1 v.2
  have hdiv_fourier : ∀ᵐ ξ : ℝ ∂volume,
      (Complex.I * (ξ : ℂ)) • stripRealFourierLI (Wkp.value 1 (v.1 0)) ξ +
        stripRealFourierLI (Wkp.value 0 (partYL 0 (v.1 1))) ξ = 0 := by
    have h0 : stripRealFourierLI (Wkp.value 0 (weakDivL v.1)) = 0 := by
      rw [hdiv, Wkp.value_zero, map_zero]
    have hadd : stripRealFourierLI (Wkp.value 0 (weakDivL v.1)) =
        stripRealFourierLI (Wkp.value 0 (partXL 0 (v.1 0))) +
        stripRealFourierLI (Wkp.value 0 (partYL 0 (v.1 1))) := by
      rw [weakDivL_def, Wkp.value_zero, Wkp.value_zero, Wkp.value_zero, map_add]
    filter_upwards [stripRealFourierLI_partXL_ae 0 (v.1 0),
      Lp.ext_iff.1 (hadd.symm.trans h0),
      Lp.coeFn_add (stripRealFourierLI (Wkp.value 0 (partXL 0 (v.1 0))))
        (stripRealFourierLI (Wkp.value 0 (partYL 0 (v.1 1)))),
      Lp.coeFn_zero CrossSectionL2 2 volume] with ξ hx h1 h2 h3
    have hsum : (stripRealFourierLI (Wkp.value 0 (partXL 0 (v.1 0))) : ℝ → CrossSectionL2) ξ +
        (stripRealFourierLI (Wkp.value 0 (partYL 0 (v.1 1))) : ℝ → CrossSectionL2) ξ = 0 := by
      rw [← Pi.add_apply, ← h2, h1, h3]; rfl
    rwa [← hx]
  have hne0 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 :=
    ae_iff.2 (by simp [(measure_singleton (0 : ℝ) : (volume : Measure ℝ) {0} = 0)])
  filter_upwards [hne0,
    exists_h1Zero_stripRealFourierLI_ae 0 (v.1 0) (hv_mem 0),
    exists_h1Zero_stripRealFourierLI_ae 0 (v.1 1) (hv_mem 1),
    hdiv_fourier] with ξ hξ ⟨w₀, hw₀, hdw₀⟩ ⟨w₁, hw₁, hdw₁⟩ hd
  have hpy : stripRealFourierLI (Wkp.value 0 (partYL 0 (v.1 1))) ξ =
      -(Complex.I * (ξ : ℂ)) • stripRealFourierLI (Wkp.value 1 (v.1 0)) ξ := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hd
  have hdw₁' : deriv w₁.1 =ᵐ[μY] fun y ↦ -(Complex.I * (ξ : ℂ)) * w₀.1 y := by
    filter_upwards [hdw₁, Lp.ext_iff.1 hpy,
      Lp.coeFn_smul (-(Complex.I * (ξ : ℂ))) (stripRealFourierLI (Wkp.value 1 (v.1 0)) ξ),
      hw₀] with y hy1 hy_eq hy2 hy3
    rw [hy1, hy_eq, hy2, Pi.smul_apply, smul_eq_mul, hy3]
  have hP : streamModePred v ξ := exists_h2Zero_of_h1Zero_div_mode hξ hw₀ hw₁ hdw₁'
  have hφ_eq : streamModeOfH1Sol v ξ = Classical.choose hP := by
    dsimp only [streamModeOfH1Sol]
    exact dite_eq_left hP
  have hb := Classical.choose_spec hP
  rw [hφ_eq]
  have hd2 : deriv (deriv (Classical.choose hP).1) =ᵐ[μY]
      (stripRealFourierLI (Wkp.value 0 (partYL 0 (v.1 0))) ξ : ℝ → ℂ) := by
    have hae_d := deriv_h1_eq_ae_of_eq_ae (Classical.choose hP).2.isInH2Interval.2
      w₀.2.isInH1Interval ((derivWithin_I1_eq_deriv_ae _).trans (hb.1.trans hw₀.symm))
    filter_upwards [deriv_derivWithin_I1_eq_deriv2_ae (Classical.choose hP).1, hae_d, hdw₀]
      with y hy1 hy2 hy3
    rw [← hy1, hy2, hy3]
  have hdy1 : (fun y ↦ -(Complex.I * (ξ : ℂ)) * deriv (Classical.choose hP).1 y) =ᵐ[μY]
      (stripRealFourierLI (Wkp.value 0 (partYL 0 (v.1 1))) ξ : ℝ → ℂ) := by
    filter_upwards [hb.1, Lp.ext_iff.1 hpy,
      Lp.coeFn_smul (-(Complex.I * (ξ : ℂ))) (stripRealFourierLI (Wkp.value 1 (v.1 0)) ξ)]
      with y hy1 hy_eq hy2
    rw [hy1, hy_eq, hy2, Pi.smul_apply, smul_eq_mul]
  exact ⟨hb.1, hd2, hb.2.1, hdy1, hb.2.2⟩

/-- **Forward stream-function / mode decomposition on `StripH1Solenoidal`**: every
`v ∈ StripH1Solenoidal` is represented in horizontal Fourier space by a measurable,
conjugate-symmetric family `φ : ℝ → H2ZeroComplex` with `v₀^∧(ξ) = φ'(ξ)`, `v₁^∧(ξ) = -iξ φ(ξ)`,
and `‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = ∫ ξ, streamModeEnergy ξ (φ ξ)`. -/
theorem exists_streamModes_of_stripH1Solenoidal (v : StripH1Solenoidal) :
    ∃ φ : ℝ → H2ZeroComplex,
      AEStronglyMeasurable (fun ξ : ℝ ↦ h2ZeroToCrossL2 (φ ξ)) volume ∧
      (∀ᵐ ξ : ℝ ∂volume,
        conjCrossL2 (h2ZeroToCrossL2 (φ (-ξ))) = h2ZeroToCrossL2 (φ ξ)) ∧
      Integrable (fun ξ : ℝ ↦ streamModeEnergy ξ (φ ξ)) volume ∧
      (∀ᵐ ξ : ℝ ∂volume,
        (stripRealFourierLI (Wkp.value 1 (v.1 0)) ξ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          deriv (φ ξ).1) ∧
      (∀ᵐ ξ : ℝ ∂volume,
        (stripRealFourierLI (Wkp.value 1 (v.1 1)) ξ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          fun y ↦ -(Complex.I * (ξ : ℂ)) * (φ ξ).1 y) ∧
      ‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2 = ∫ ξ : ℝ, streamModeEnergy ξ (φ ξ) := by
  let φ := streamModeOfH1Sol v
  have hφ_props := streamModeOfH1Sol_props v
  have hmeas_φ : AEStronglyMeasurable (fun ξ : ℝ ↦ h2ZeroToCrossL2 (φ ξ)) volume := by
    have hm : AEStronglyMeasurable (fun ξ : ℝ ↦
        (-(Complex.I * (ξ : ℂ))⁻¹) • stripRealFourierLI (Wkp.value 1 (v.1 1)) ξ) volume :=
      ((continuous_const.mul
          Complex.continuous_ofReal).measurable.inv.neg.aestronglyMeasurable).smul
        (Lp.aestronglyMeasurable _)
    exact hm.congr (hφ_props.mono fun _ h ↦ h.2.2.2.2.symm)
  have hconj_φ : ∀ᵐ ξ : ℝ ∂volume,
      conjCrossL2 (h2ZeroToCrossL2 (φ (-ξ))) = h2ZeroToCrossL2 (φ ξ) := by
    have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) * ξ) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
    have hneg : ∀ᵐ ξ : ℝ ∂volume, h2ZeroToCrossL2 (φ (-ξ)) =
        (-(Complex.I * ((-ξ : ℝ) : ℂ))⁻¹) • stripRealFourierLI (Wkp.value 1 (v.1 1)) (-ξ) := by
      filter_upwards [hqmp.ae (hφ_props.mono fun _ h ↦ h.2.2.2.2)] with ξ hξ
      simpa only [neg_one_mul] using hξ
    filter_upwards [hneg, hφ_props, conjCrossL2_stripRealFourierLI_ae (Wkp.value 1 (v.1 1))]
      with ξ hn hp hc
    rw [hn, hp.2.2.2.2, conjCrossL2_smul_c, hc]
    congr 1
    simp [Complex.conj_I]
  have h_eq_integrable : (fun ξ : ℝ ↦ streamModeEnergy ξ (φ ξ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ‖stripRealFourierLI (Wkp.value 1 (v.1 0)) ξ‖ ^ 2 +
        ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (v.1 0))) ξ‖ ^ 2 +
        ‖stripRealFourierLI (Wkp.value 0 (partYL 0 (v.1 0))) ξ‖ ^ 2 +
        ‖stripRealFourierLI (Wkp.value 1 (v.1 1)) ξ‖ ^ 2 +
        ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (v.1 1))) ξ‖ ^ 2 +
        ‖stripRealFourierLI (Wkp.value 0 (partYL 0 (v.1 1))) ξ‖ ^ 2 := by
    filter_upwards [hφ_props, stripRealFourierLI_partXL_ae 0 (v.1 0),
      stripRealFourierLI_partXL_ae 0 (v.1 1)] with ξ ⟨h0, h0y, h1, h1y, _⟩ hx0 hx1
    exact @streamModeEnergy_of_fourier_ae ξ (φ ξ)
      (stripRealFourierLI (Wkp.value 1 (v.1 0)) ξ)
      (stripRealFourierLI (Wkp.value 0 (partXL 0 (v.1 0))) ξ)
      (stripRealFourierLI (Wkp.value 0 (partYL 0 (v.1 0))) ξ)
      (stripRealFourierLI (Wkp.value 1 (v.1 1)) ξ)
      (stripRealFourierLI (Wkp.value 0 (partXL 0 (v.1 1))) ξ)
      (stripRealFourierLI (Wkp.value 0 (partYL 0 (v.1 1))) ξ)
      h0 h0y h1 h1y hx0 hx1
  obtain ⟨hint_φ, hnorm_φ⟩ := stripH1Solenoidal_norm_eq_sum_fourier (v.1 0) (v.1 1) h_eq_integrable
  exact ⟨φ, hmeas_φ, hconj_φ, hint_φ, hφ_props.mono fun _ h ↦ h.1.symm,
    hφ_props.mono fun _ h ↦ h.2.2.1.symm, hnorm_φ⟩

end StreamH1Correspondence

end TauCeti.PDE.ChannelStokes
