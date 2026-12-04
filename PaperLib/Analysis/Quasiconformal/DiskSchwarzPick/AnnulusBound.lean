module

public import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersBeurling
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import PaperLib.Analysis.Quasiconformal.PlaneDiskObstruction
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.MeasureTheory.Integral.Circle.LIntegral

/-!
# Annulus Modulus Distortion Bound for $C^1$ Beltrami Homeomorphisms

This module proves an explicit logarithmic modulus distortion bound for a global $C^1$
homeomorphism $\Phi : \mathbb{C} \simeq_t \mathbb{C}$ solving a $K$-Beltrami equation and
mapping $(0, R, R^{-1}) \mapsto (0, R', (R')^{-1})$ with $1 / \sqrt{2} < R, R' < 1$:
$$
\frac{1}{K} \log\frac{R^2}{1 - R^2} \le \log\frac{2 (R')^2}{1 - (R')^2} + 4\pi^2.
$$
By shifting $F(z) = \Phi(z + R) - R'$, the concentric annulus
$A_{d, R} = \{z : d < |z| < R\}$ with $d = R^{-1} - R$ maps to a planar annulus
$A' = F(A_{d, R})$ whose inner Jordan curve separates $\{0, d'\}$ from $-R'$, where
$d' = (R')^{-1} - R'$. Outer-dilatation quasi-invariance of conformal $2$-modulus yields
$\frac{1}{2\pi}\log(R / d) \le K \, M(A')$, while an explicit three-piece admissible metric
$\rho = \max(\rho_1, \rho_2, \rho_3)$ on $A'$ gives the elementary upper bound
$M(A') \le \frac{1}{2\pi}\log(2 R' / d') + 2\pi$.

## Main declarations

- `PaperLib.Complex.log_div_one_sub_sq_le_of_c1_symmetric`: logarithmic comparison between
  $R^2 / (1 - R^2)$ and $(R')^2 / (1 - (R')^2)$ for a $C^1$ global $K$-quasiconformal
  homeomorphism mapping $0 \mapsto 0$, $R \mapsto R'$, and $R^{-1} \mapsto (R')^{-1}$.

## References

- O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd ed.,
  Grundlehren der mathematischen Wissenschaften **126**, Springer, Berlin–Heidelberg, 1973,
  Ch. I §§6–7 and Ch. II §3.
- J. Väisälä, *Lectures on $n$-Dimensional Quasiconformal Mappings*, Lecture Notes in
  Mathematics **229**, Springer, Berlin–Heidelberg, 1971, Ch. 1–2.
-/

public section

open Set Filter Metric MeasureTheory
open PaperLib.MeasureTheory
open scoped ENNReal NNReal Topology ComplexConjugate

namespace PaperLib.Complex

/-! ### 1. Outer Dilatation Bound for Wirtinger Derivatives -/

private noncomputable def wirtingerCLE (a μ : ℂ) (ha : a ≠ 0) (hμ : ‖μ‖ < 1) :
    ℂ ≃L[ℝ] ℂ := by
  have hden : (‖a‖ ^ 2 * (1 - ‖μ‖ ^ 2) : ℂ) ≠ 0 := by
    have hpos : 0 < ‖a‖ ^ 2 * (1 - ‖μ‖ ^ 2) := by
      have ha2 : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
      have h1 : 0 < 1 - ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
      positivity
    exact_mod_cast hpos.ne'
  let f : ℂ →L[ℝ] ℂ := _root_.Complex.AhlforsBers.wirtingerCLM a (μ * a)
  let c : ℂ := ((‖a‖ ^ 2 * (1 - ‖μ‖ ^ 2) : ℝ) : ℂ)⁻¹
  let g : ℂ →L[ℝ] ℂ := _root_.Complex.AhlforsBers.wirtingerCLM (c * conj a) (-c * μ * a)
  have hcc : (a * conj a : ℂ) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, _root_.Complex.conj_mul']; push_cast; rfl
  have hμμ : (μ * conj μ : ℂ) = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, _root_.Complex.conj_mul']; push_cast; rfl
  have hc_mul : c * (((‖a‖ ^ 2 : ℝ) : ℂ) * (1 - ((‖μ‖ ^ 2 : ℝ) : ℂ))) = 1 := by
    dsimp only [c]; push_cast; exact inv_mul_cancel₀ hden
  refine ContinuousLinearEquiv.equivOfInverse f g (fun z ↦ ?_) (fun w ↦ ?_)
  · simp only [f, g, _root_.Complex.AhlforsBers.wirtingerCLM_apply, map_add, map_mul,
      _root_.Complex.conj_conj]
    calc _ = c * ((a * conj a) * (1 - μ * conj μ)) * z := by ring
      _ = c * (((‖a‖ ^ 2 : ℝ) : ℂ) * (1 - ((‖μ‖ ^ 2 : ℝ) : ℂ))) * z := by rw [hcc, hμμ]
      _ = 1 * z := by rw [hc_mul]
      _ = z := one_mul z
  · have hc_real : conj c = c := by
      dsimp only [c]; rw [map_inv₀, _root_.Complex.conj_ofReal]
    simp only [f, g, _root_.Complex.AhlforsBers.wirtingerCLM_apply, map_add, map_mul, map_neg,
      _root_.Complex.conj_conj, hc_real]
    calc _ = c * ((a * conj a) * (1 - μ * conj μ)) * w := by ring
      _ = c * (((‖a‖ ^ 2 : ℝ) : ℂ) * (1 - ((‖μ‖ ^ 2 : ℝ) : ℂ))) * w := by rw [hcc, hμμ]
      _ = 1 * w := by rw [hc_mul]
      _ = w := one_mul w

private lemma wirtingerCLE_outerDilatation_le {K : ℝ} (hK : 1 ≤ K) {a μ : ℂ}
    (ha : a ≠ 0) (hμ : ‖μ‖ ≤ (K - 1) / (K + 1)) :
    let hμ_lt : ‖μ‖ < 1 := lt_of_le_of_lt hμ (by
      rw [div_lt_one (by linarith : 0 < K + 1)]; linarith)
    let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := _root_.Complex.orthonormalBasisOneI.repr
    (ι.symm.toContinuousLinearEquiv.trans
      ((wirtingerCLE a μ ha hμ_lt).trans ι.toContinuousLinearEquiv)).outerDilatation ≤ K := by
  have hK1 : 0 < K + 1 := by linarith
  have hμ_lt : ‖μ‖ < 1 := lt_of_le_of_lt hμ ((div_lt_one hK1).mpr (by linarith))
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := _root_.Complex.orthonormalBasisOneI.repr
  let e₀ : ℂ ≃L[ℝ] ℂ := wirtingerCLE a μ ha hμ_lt
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ι.symm.toContinuousLinearEquiv.trans (e₀.trans ι.toContinuousLinearEquiv)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  change e.outerDilatation ≤ K
  rw [ContinuousLinearEquiv.outerDilatation_eq_linearDilatation_of_finrank_eq_two hfin,
    ContinuousLinearEquiv.linearDilatation_def]
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h1m_pos : 0 < 1 - ‖μ‖ := by linarith
  have hnorm_e : ‖(e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤
      ‖a‖ * (1 + ‖μ‖) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    change ‖ι (e₀ (ι.symm x))‖ ≤ ‖a‖ * (1 + ‖μ‖) * ‖x‖
    rw [ι.norm_map]
    have happly : e₀ (ι.symm x) = a * ι.symm x + μ * a * conj (ι.symm x) :=
      _root_.Complex.AhlforsBers.wirtingerCLM_apply a (μ * a) (ι.symm x)
    rw [happly]
    calc ‖a * ι.symm x + μ * a * conj (ι.symm x)‖
        ≤ ‖a * ι.symm x‖ + ‖μ * a * conj (ι.symm x)‖ := norm_add_le _ _
      _ = ‖a‖ * ‖ι.symm x‖ + ‖μ‖ * ‖a‖ * ‖ι.symm x‖ := by
          rw [norm_mul, norm_mul, norm_mul, _root_.Complex.norm_conj]
      _ = ‖a‖ * (1 + ‖μ‖) * ‖x‖ := by rw [ι.symm.norm_map]; ring
  have hnorm_symm : ‖(e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤
      (‖a‖ * (1 - ‖μ‖))⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    change ‖e.symm y‖ ≤ (‖a‖ * (1 - ‖μ‖))⁻¹ * ‖y‖
    set z : ℂ := e₀.symm (ι.symm y)
    have hlow : ‖a‖ * (1 - ‖μ‖) * ‖z‖ ≤ ‖e₀ z‖ := by
      have happly : e₀ z = a * z + μ * a * conj z :=
        _root_.Complex.AhlforsBers.wirtingerCLM_apply a (μ * a) z
      rw [happly]
      have htri := norm_sub_norm_le (a * z) (-(μ * a * conj z))
      simp only [sub_neg_eq_add, norm_neg, norm_mul, _root_.Complex.norm_conj] at htri
      linarith
    have hez : e₀ z = ι.symm y := e₀.apply_symm_apply _
    rw [hez, ι.symm.norm_map] at hlow
    have hsymm_eq : ‖e.symm y‖ = ‖z‖ := by
      have : e.symm y = ι z := rfl
      rw [this, ι.norm_map]
    rw [hsymm_eq]
    have hpos : 0 < ‖a‖ * (1 - ‖μ‖) := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ hpos]
    linarith
  have hfrac : (1 + ‖μ‖) / (1 - ‖μ‖) ≤ K := by
    rw [div_le_iff₀ h1m_pos]
    have hμ' : (K + 1) * ‖μ‖ ≤ K - 1 := by
      have := (le_div_iff₀ hK1).mp hμ
      linarith
    nlinarith
  calc ‖(e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ *
        ‖(e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖
      ≤ (‖a‖ * (1 + ‖μ‖)) * (‖a‖ * (1 - ‖μ‖))⁻¹ :=
        mul_le_mul hnorm_e hnorm_symm (norm_nonneg _) (by positivity)
    _ = (1 + ‖μ‖) / (1 - ‖μ‖) := by
        field_simp [ha_pos.ne', h1m_pos.ne']
    _ ≤ K := hfrac

/-! ### 2. 1-Lipschitz Crossing Measure Lemma for Closed Loops -/

private lemma volume_inter_Ioo_preimage_ge_of_bounds {φ : ℝ → ℝ} {u v p q r₁ r₂ : ℝ}
    (huv : u ≤ v) (hlip : LipschitzOnWith 1 φ (Icc u v))
    (hr₁ : p ≤ r₁) (hr₂ : r₂ ≤ q)
    (hord : (φ u ≤ r₁ ∧ r₂ ≤ φ v) ∨ (r₂ ≤ φ u ∧ φ v ≤ r₁)) :
    ENNReal.ofReal (r₂ - r₁) ≤ volume (Ioo u v ∩ φ ⁻¹' Icc p q) := by
  by_cases hr : r₁ ≤ r₂
  · have hsub : Icc r₁ r₂ ⊆ φ '' Icc u v := by
      rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (Icc_subset_Icc h1 h2).trans (intermediate_value_Icc huv hlip.continuousOn)
      · exact (Icc_subset_Icc h2 h1).trans (intermediate_value_Icc' huv hlip.continuousOn)
    have hsub' : Icc r₁ r₂ ⊆ φ '' (Icc u v ∩ φ ⁻¹' Icc p q) := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := hsub hy
      exact ⟨t, ⟨ht, Icc_subset_Icc hr₁ hr₂ hy⟩, rfl⟩
    have hvol_le : volume (Icc r₁ r₂) ≤ volume (Icc u v ∩ φ ⁻¹' Icc p q) := by
      calc volume (Icc r₁ r₂)
          ≤ volume (φ '' (Icc u v ∩ φ ⁻¹' Icc p q)) := measure_mono hsub'
        _ = μH[1] (φ '' (Icc u v ∩ φ ⁻¹' Icc p q)) := by rw [hausdorffMeasure_real]
        _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Icc u v ∩ φ ⁻¹' Icc p q) :=
            (hlip.mono inter_subset_left).hausdorffMeasure_image_le (by norm_num)
        _ = volume (Icc u v ∩ φ ⁻¹' Icc p q) := by simp [hausdorffMeasure_real]
    have hae : (Ioo u v ∩ φ ⁻¹' Icc p q : Set ℝ) =ᵐ[volume] Icc u v ∩ φ ⁻¹' Icc p q :=
      Ioo_ae_eq_Icc.inter .rfl
    rw [measure_congr hae, ← Real.volume_Icc]
    exact hvol_le
  · push Not at hr
    rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
    exact bot_le

private lemma volume_crossing_loop_ge {φ : ℝ → ℝ} {L p q : ℝ}
    (hpq : p ≤ q) (hlip : LipschitzOnWith 1 φ (Icc 0 L))
    (hclosed : φ 0 = φ L)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 L) (hs₂ : s₂ ∈ Icc 0 L)
    (hφ₁ : φ s₁ ≤ p) (hφ₂ : q ≤ φ s₂) :
    ENNReal.ofReal (2 * (q - p)) ≤ volume (Icc 0 L ∩ φ ⁻¹' Icc p q) := by
  have hclosed_S : IsClosed (Icc 0 L ∩ φ ⁻¹' Icc p q) :=
    hlip.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc
  have hmeas_piece : ∀ {u v : ℝ}, 0 ≤ u → v ≤ L → MeasurableSet (Ioo u v ∩ φ ⁻¹' Icc p q) := by
    intro u v hu hv
    have heq : Ioo u v ∩ φ ⁻¹' Icc p q = Ioo u v ∩ (Icc 0 L ∩ φ ⁻¹' Icc p q) := by
      ext x; constructor
      · rintro ⟨hx, hφx⟩; exact ⟨hx, ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩, hφx⟩
      · rintro ⟨hx, -, hφx⟩; exact ⟨hx, hφx⟩
    rw [heq]
    exact measurableSet_Ioo.inter hclosed_S.measurableSet
  have hmain : ∀ {a b : ℝ}, a ∈ Icc 0 L → b ∈ Icc 0 L → a ≤ b →
      ((φ a ≤ p ∧ q ≤ φ b) ∨ (q ≤ φ a ∧ φ b ≤ p)) →
      ENNReal.ofReal (2 * (q - p)) ≤ volume (Icc 0 L ∩ φ ⁻¹' Icc p q) := by
    intro a b ha hb hab hcase
    set c : ℝ := max p (min q (φ 0))
    have hc_ge : p ≤ c := le_max_left _ _
    have hc_le : c ≤ q := max_le hpq (min_le_left _ _)
    have hmid : ENNReal.ofReal (q - p) ≤ volume (Ioo a b ∩ φ ⁻¹' Icc p q) :=
      volume_inter_Ioo_preimage_ge_of_bounds hab (hlip.mono (Icc_subset_Icc ha.1 hb.2))
        le_rfl le_rfl hcase
    have hleft_right : ENNReal.ofReal (q - p) ≤
        volume (Ioo 0 a ∩ φ ⁻¹' Icc p q) + volume (Ioo b L ∩ φ ⁻¹' Icc p q) := by
      rcases hcase with ⟨hφa, hφb⟩ | ⟨hφa, hφb⟩
      · have hL_part : ENNReal.ofReal (c - p) ≤ volume (Ioo 0 a ∩ φ ⁻¹' Icc p q) := by
          by_cases hφ0 : p ≤ φ 0
          · have hc_le0 : c ≤ φ 0 := max_le hφ0 (min_le_right q (φ 0))
            exact volume_inter_Ioo_preimage_ge_of_bounds ha.1
              (hlip.mono (Icc_subset_Icc le_rfl ha.2)) le_rfl hc_le (.inr ⟨hc_le0, hφa⟩)
          · push Not at hφ0
            have hc_eq : c = p := by
              dsimp only [c]
              rw [min_eq_right (hφ0.le.trans hpq), max_eq_left hφ0.le]
            rw [hc_eq, sub_self, ENNReal.ofReal_zero]; exact bot_le
        have hR_part : ENNReal.ofReal (q - c) ≤ volume (Ioo b L ∩ φ ⁻¹' Icc p q) := by
          by_cases hφ0 : φ 0 ≤ q
          · have h0_le_c : φ L ≤ c := by
              rw [← hclosed]; exact (le_max_right p _).trans_eq' (by rw [min_eq_right hφ0])
            exact volume_inter_Ioo_preimage_ge_of_bounds hb.2
              (hlip.mono (Icc_subset_Icc hb.1 le_rfl)) hc_ge le_rfl (.inr ⟨hφb, h0_le_c⟩)
          · push Not at hφ0
            have hc_eq : c = q := by
              dsimp only [c]
              rw [min_eq_left hφ0.le, max_eq_right hpq]
            rw [hc_eq, sub_self, ENNReal.ofReal_zero]; exact bot_le
        calc ENNReal.ofReal (q - p)
            = ENNReal.ofReal ((c - p) + (q - c)) := by congr 1; ring
          _ = ENNReal.ofReal (c - p) + ENNReal.ofReal (q - c) :=
              ENNReal.ofReal_add (sub_nonneg.mpr hc_ge) (sub_nonneg.mpr hc_le)
          _ ≤ volume (Ioo 0 a ∩ φ ⁻¹' Icc p q) + volume (Ioo b L ∩ φ ⁻¹' Icc p q) :=
              add_le_add hL_part hR_part
      · have hL_part : ENNReal.ofReal (q - c) ≤ volume (Ioo 0 a ∩ φ ⁻¹' Icc p q) := by
          by_cases hφ0 : φ 0 ≤ q
          · have h0_le_c : φ 0 ≤ c := (le_max_right p _).trans_eq' (by rw [min_eq_right hφ0])
            exact volume_inter_Ioo_preimage_ge_of_bounds ha.1
              (hlip.mono (Icc_subset_Icc le_rfl ha.2)) hc_ge le_rfl (.inl ⟨h0_le_c, hφa⟩)
          · push Not at hφ0
            have hc_eq : c = q := by
              dsimp only [c]
              rw [min_eq_left hφ0.le, max_eq_right hpq]
            rw [hc_eq, sub_self, ENNReal.ofReal_zero]; exact bot_le
        have hR_part : ENNReal.ofReal (c - p) ≤ volume (Ioo b L ∩ φ ⁻¹' Icc p q) := by
          by_cases hφ0 : p ≤ φ 0
          · have hc_le0 : c ≤ φ L := by
              rw [← hclosed]; exact max_le hφ0 (min_le_right q (φ 0))
            exact volume_inter_Ioo_preimage_ge_of_bounds hb.2
              (hlip.mono (Icc_subset_Icc hb.1 le_rfl)) le_rfl hc_le (.inl ⟨hφb, hc_le0⟩)
          · push Not at hφ0
            have hc_eq : c = p := by
              dsimp only [c]
              rw [min_eq_right (hφ0.le.trans hpq), max_eq_left hφ0.le]
            rw [hc_eq, sub_self, ENNReal.ofReal_zero]; exact bot_le
        calc ENNReal.ofReal (q - p)
            = ENNReal.ofReal ((q - c) + (c - p)) := by congr 1; ring
          _ = ENNReal.ofReal (q - c) + ENNReal.ofReal (c - p) :=
              ENNReal.ofReal_add (sub_nonneg.mpr hc_le) (sub_nonneg.mpr hc_ge)
          _ ≤ volume (Ioo 0 a ∩ φ ⁻¹' Icc p q) + volume (Ioo b L ∩ φ ⁻¹' Icc p q) :=
              add_le_add hL_part hR_part
    have hdisj1 : Disjoint (Ioo 0 a ∩ φ ⁻¹' Icc p q) (Ioo a b ∩ φ ⁻¹' Icc p q) :=
      Disjoint.mono inter_subset_left inter_subset_left
        (Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt_of_ge h1.2.le h2.1)
    have hdisj2 : Disjoint ((Ioo 0 a ∩ φ ⁻¹' Icc p q) ∪ (Ioo a b ∩ φ ⁻¹' Icc p q))
        (Ioo b L ∩ φ ⁻¹' Icc p q) :=
      Disjoint.union_left
        (Disjoint.mono inter_subset_left inter_subset_left
          (Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt_of_ge (h1.2.le.trans hab) h2.1))
        (Disjoint.mono inter_subset_left inter_subset_left
          (Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt_of_ge h1.2.le h2.1))
    have hsub_union :
        ((Ioo 0 a ∩ φ ⁻¹' Icc p q) ∪ (Ioo a b ∩ φ ⁻¹' Icc p q)) ∪
          (Ioo b L ∩ φ ⁻¹' Icc p q) ⊆ Icc 0 L ∩ φ ⁻¹' Icc p q := by
      refine union_subset (union_subset ?_ ?_) ?_
      · exact inter_subset_inter_left _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ha.2))
      · exact inter_subset_inter_left _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2))
      · exact inter_subset_inter_left _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc hb.1 le_rfl))
    calc ENNReal.ofReal (2 * (q - p))
        = ENNReal.ofReal ((q - p) + (q - p)) := by congr 1; ring
      _ = ENNReal.ofReal (q - p) + ENNReal.ofReal (q - p) :=
          ENNReal.ofReal_add (sub_nonneg.mpr hpq) (sub_nonneg.mpr hpq)
      _ ≤ (volume (Ioo 0 a ∩ φ ⁻¹' Icc p q) + volume (Ioo b L ∩ φ ⁻¹' Icc p q)) +
            volume (Ioo a b ∩ φ ⁻¹' Icc p q) := add_le_add hleft_right hmid
      _ = volume (Ioo 0 a ∩ φ ⁻¹' Icc p q) + volume (Ioo a b ∩ φ ⁻¹' Icc p q) +
            volume (Ioo b L ∩ φ ⁻¹' Icc p q) := by ring
      _ = volume (((Ioo 0 a ∩ φ ⁻¹' Icc p q) ∪ (Ioo a b ∩ φ ⁻¹' Icc p q)) ∪
            (Ioo b L ∩ φ ⁻¹' Icc p q)) := by
          rw [measure_union hdisj2 (hmeas_piece hb.1 le_rfl),
            measure_union hdisj1 (hmeas_piece ha.1 hb.2)]
      _ ≤ volume (Icc 0 L ∩ φ ⁻¹' Icc p q) := measure_mono hsub_union
  rcases le_total s₁ s₂ with h12 | h21
  · exact hmain hs₁ hs₂ h12 (.inl ⟨hφ₁, hφ₂⟩)
  · exact hmain hs₂ hs₁ h21 (.inr ⟨hφ₂, hφ₁⟩)

/-! ### 3. Explicit Three-Piece Admissible Metric Upper Bound on `F '' A_{d, R}` -/

private lemma max_sq_le_add_sq (a b : ℝ≥0∞) : (max a b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

private lemma annulusModulusExt_image_le {F : ℂ ≃ₜ ℂ} {d R d' R' : ℝ}
    (hd : 0 < d) (hdR : d < R) (hd' : 0 < d') (hd'R' : d' < R')
    (hF0 : F 0 = 0) (hFd : F d = d') (hFR : F (-R) = -R') :
    _root_.Complex.annulusModulusExt (F '' _root_.Complex.openAnnulusZero d R) ≤
      ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.log (2 * R' / d') + 2 * Real.pi) := by
  have hR : 0 < R := hd.trans hdR
  have hR' : 0 < R' := hd'.trans hd'R'
  have h2R' : d' < 2 * R' := by linarith
  set A' : Set ℂ := F '' _root_.Complex.openAnnulusZero d R
  obtain ⟨hJ₁, hI₁, hH₁⟩ :=
    _root_.Complex.image_ball_and_closedBall_eq_jordanInside_and_filledHull (U := univ) hd
      (subset_univ _) F.continuous.continuousOn F.injective.injOn
  obtain ⟨hJ₂, hI₂, -⟩ :=
    _root_.Complex.image_ball_and_closedBall_eq_jordanInside_and_filledHull (U := univ) hR
      (subset_univ _) F.continuous.continuousOn F.injective.injOn
  have hse : TauCeti.JordanStrictlyEncloses (F '' sphere (0 : ℂ) d) (F '' sphere (0 : ℂ) R) := by
    rw [TauCeti.jordanStrictlyEncloses_iff, ← hI₂]
    exact image_mono fun z hz ↦
      mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt hdR)
  have hA'_eq : A' = TauCeti.jordanAnnulus (F '' sphere (0 : ℂ) d) (F '' sphere (0 : ℂ) R) := by
    dsimp only [A']
    rw [TauCeti.jordanAnnulus_def, ← hI₂, ← hH₁,
      _root_.Complex.openAnnulusZero_eq_ball_sdiff_closedBall]
    exact (F.injective.injOn.mono (subset_univ _)).image_sdiff_subset (closedBall_subset_ball hdR)
  have h0_H₁ : (0 : ℂ) ∈ TauCeti.filledHull (F '' sphere (0 : ℂ) d) := by
    rw [← hH₁]; exact ⟨0, mem_closedBall_self hd.le, hF0⟩
  have hd'_H₁ : (d' : ℂ) ∈ TauCeti.filledHull (F '' sphere (0 : ℂ) d) := by
    rw [← hH₁, ← hFd]
    refine mem_image_of_mem F ?_
    rw [mem_closedBall_zero_iff, _root_.Complex.norm_real, Real.norm_of_nonneg hd.le]
  have hnegR'_J₂ : (-R' : ℂ) ∈ F '' sphere (0 : ℂ) R := by
    rw [← hFR]
    refine mem_image_of_mem F ?_
    rw [mem_sphere_zero_iff_norm, norm_neg, _root_.Complex.norm_real, Real.norm_of_nonneg hR.le]
  let ρ₁ : ℂ → ℝ≥0∞ :=
    (_root_.Complex.openAnnulusZero d' (2 * R')).indicator fun z ↦
      ENNReal.ofReal (2 * Real.pi * ‖z‖)⁻¹
  let ρ₂ : ℂ → ℝ≥0∞ :=
    (closedBall (0 : ℂ) (2 * d')).indicator fun _ ↦ ENNReal.ofReal (2 * d')⁻¹
  let S₃ : Set ℂ := {z : ℂ | R' ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R'}
  let ρ₃ : ℂ → ℝ≥0∞ := S₃.indicator fun _ ↦ ENNReal.ofReal (2 * R')⁻¹
  let ρ : ℂ → ℝ≥0∞ := fun z ↦ max (ρ₁ z) (max (ρ₂ z) (ρ₃ z))
  have hS₃_meas : MeasurableSet S₃ :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hρ₁_meas : Measurable ρ₁ :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul continuous_norm.measurable).inv)
      |>.indicator (_root_.Complex.measurableSet_openAnnulusZero d' (2 * R'))
  have hρ₂_meas : Measurable ρ₂ := measurable_const.indicator measurableSet_closedBall
  have hρ₃_meas : Measurable ρ₃ := measurable_const.indicator hS₃_meas
  have hρ_meas : Measurable ρ := hρ₁_meas.max (hρ₂_meas.max hρ₃_meas)
  have hρ_adm : ρ ∈ admissibleDensities (_root_.Complex.annulusSeparatingCurves A') := by
    refine ⟨hρ_meas, fun γ hγ hrect ↦ ?_⟩
    set Γ : Set ℂ := γ '' Icc 0 1
    have hΓ : TauCeti.IsJordanCurve Γ := hγ.isJordanCurve_image
    have h0_in : (0 : ℂ) ∈ TauCeti.jordanInside Γ :=
      hγ.2.2.2.2 _ _ hJ₁ hJ₂ hse hA'_eq h0_H₁
    have hd'_in : (d' : ℂ) ∈ TauCeti.jordanInside Γ :=
      hγ.2.2.2.2 _ _ hJ₁ hJ₂ hse hA'_eq hd'_H₁
    have hnegR'_not : (-R' : ℂ) ∉ TauCeti.jordanInside Γ := by
      have hΓ_in_I₂ : Γ ⊆ TauCeti.jordanInside (F '' sphere (0 : ℂ) R) := by
        rintro _ ⟨t, ht, rfl⟩
        have hmem : γ t ∈ TauCeti.jordanAnnulus (F '' sphere (0 : ℂ) d) (F '' sphere (0 : ℂ) R) :=
          hA'_eq ▸ hγ.2.2.2.1 ht
        exact (TauCeti.mem_jordanAnnulus_iff.mp hmem).1
      have henc : TauCeti.JordanStrictlyEncloses Γ (F '' sphere (0 : ℂ) R) :=
        TauCeti.jordanStrictlyEncloses_iff.mpr hΓ_in_I₂
      have hsub := (TauCeti.jordanInside_subset_filledHull Γ).trans
        (henc.filledHull_subset_jordanInside hΓ hJ₂)
      intro hin
      exact (TauCeti.mem_jordanInside_iff.mp (hsub hin)).2 hnegR'_J₂
    set η : ℝ → ℂ := naturalParameterization γ (Icc 0 1) 0
    set L : ℝ := (eVariationOn γ (Icc 0 1)).toReal
    have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
    have himg : η '' Icc 0 L = Γ :=
      hrect.2.image_naturalParameterization_Icc hrect.1 zero_le_one
    have hη_closed : η 0 = η L :=
      hrect.2.naturalParameterization_zero_eq_naturalParameterization_toReal_eVariationOn
        zero_le_one hγ.2.1
    have hφ_lip : LipschitzOnWith 1 (fun s : ℝ ↦ ‖η s‖) (Icc 0 L) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact (abs_norm_sub_norm_le (η x) (η y)).trans <| by
        simpa [dist_eq_norm] using
          hrect.lipschitzOnWith_naturalParameterization.dist_le_mul x hx y hy
    rw [hrect.curveELIntegral_eq]
    by_cases hcase1 : ∀ s ∈ Icc 0 L, d' < ‖η s‖ ∧ ‖η s‖ < 2 * R'
    · -- Case 1: entire loop lies in `openAnnulusZero d' (2 * R')`, use `ρ₁` + winding number
      have h0_sdiff : (0 : ℂ) ∈ TauCeti.filledHull Γ \ Γ :=
        TauCeti.jordanInside_def Γ ▸ h0_in
      have h0_not_η : (0 : ℂ) ∉ η '' uIcc 0 L :=
        (uIcc_of_le hL_nn ▸ himg).symm ▸ h0_sdiff.2
      have hwind_norm : ‖TauCeti.Contour.windingNumber η 0 L 0‖ = 1 := by
        rw [ContinuousOn.windingNumber_naturalParameterization_eq_jordanSign
          hrect.1 hγ.2.1 hγ.2.2.1 h0_sdiff]
        rcases BoundedVariationOn.jordanSign_naturalParameterization_eq_one_or_neg_one
          zero_lt_one hrect.2 hrect.1 hγ.2.1 hγ.2.2.1 with hs | hs <;> simp [hs]
      have hint_norm : 2 * Real.pi = ‖∫ s in 0..L, (η s)⁻¹ * deriv η s‖ := by
        have hn := congrArg norm ((hrect.2.absolutelyContinuousOnInterval_naturalParameterization
          hrect.1 zero_le_one).windingNumber_eq_integral h0_not_η)
        rw [hwind_norm, norm_mul, norm_inv, norm_mul, norm_mul, _root_.Complex.norm_two,
          _root_.Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          _root_.Complex.norm_I, mul_one] at hn
        simp only [sub_zero] at hn
        linarith [(eq_inv_mul_iff_mul_eq₀ Real.two_pi_pos.ne').mp hn]
      have h2π_le : ENNReal.ofReal (2 * Real.pi) ≤ ∫⁻ s in Icc 0 L, ENNReal.ofReal ‖η s‖⁻¹ := by
        rw [hint_norm, intervalIntegral.integral_of_le hL_nn, ofReal_norm,
          ← restrict_Ioo_eq_restrict_Icc]
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        rw [← restrict_Ioo_eq_restrict_Ioc]
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
        have hlip_d : ‖deriv η s‖ ≤ 1 := by
          simpa using norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs.1 hs.2)
            hrect.lipschitzOnWith_naturalParameterization
        rw [← ofReal_norm, norm_mul, norm_inv]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg _)) hlip_d)
      calc (1 : ℝ≥0∞)
          = ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
              inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ s in Icc 0 L, ENNReal.ofReal ‖η s‖⁻¹ := by gcongr
        _ = ∫⁻ s in Icc 0 L, ρ₁ (η s) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
            dsimp only [ρ₁]
            rw [indicator_of_mem (show η s ∈ _root_.Complex.openAnnulusZero d' (2 * R') from
              hcase1 s hs), ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
            congr 1; ring
        _ ≤ ∫⁻ s in Icc 0 L, ρ (η s) :=
            setLIntegral_mono' measurableSet_Icc fun s _ ↦ le_max_left _ _
    · push Not at hcase1
      obtain ⟨s₀, hs₀, hbad⟩ := hcase1
      by_cases hlow : ‖η s₀‖ ≤ d'
      · -- Case 2: loop hits `‖z‖ ≤ d'`, use `ρ₂`
        by_cases hall : ∀ s ∈ Icc 0 L, ‖η s‖ ≤ 2 * d'
        · -- Subcase 2a: loop stays inside `closedBall 0 (2 * d')`, total length ≥ 2 * d'
          have hΓ_in_3 : Γ ⊆ TauCeti.jordanInside (sphere (0 : ℂ) (3 * d')) := by
            rw [TauCeti.jordanInside_sphere 0 (by positivity)]
            intro z hz
            obtain ⟨s, hs, rfl⟩ := himg ▸ hz
            rw [mem_ball_zero_iff]
            linarith [hall s hs]
          have h3_not : (3 * d' : ℂ) ∉ TauCeti.jordanInside Γ := by
            have henc : TauCeti.JordanStrictlyEncloses Γ (sphere (0 : ℂ) (3 * d')) :=
              TauCeti.jordanStrictlyEncloses_iff.mpr hΓ_in_3
            have hsub := (TauCeti.jordanInside_subset_filledHull Γ).trans
              (henc.filledHull_subset_jordanInside hΓ
                (TauCeti.isJordanCurve_sphere 0 (by positivity)))
            intro hin
            have hm := hsub hin
            rw [TauCeti.jordanInside_sphere 0 (by positivity), mem_ball_zero_iff] at hm
            have hn : ‖(3 * d' : ℂ)‖ = 3 * d' := by
              rw [show (3 * d' : ℂ) = ((3 * d' : ℝ) : ℂ) by push_cast; rfl,
                _root_.Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            linarith
          have hneg3_not : (-(3 * d' : ℂ)) ∉ TauCeti.jordanInside Γ := by
            have henc : TauCeti.JordanStrictlyEncloses Γ (sphere (0 : ℂ) (3 * d')) :=
              TauCeti.jordanStrictlyEncloses_iff.mpr hΓ_in_3
            have hsub := (TauCeti.jordanInside_subset_filledHull Γ).trans
              (henc.filledHull_subset_jordanInside hΓ
                (TauCeti.isJordanCurve_sphere 0 (by positivity)))
            intro hin
            have hm := hsub hin
            rw [TauCeti.jordanInside_sphere 0 (by positivity), mem_ball_zero_iff, norm_neg] at hm
            have hn : ‖(3 * d' : ℂ)‖ = 3 * d' := by
              rw [show (3 * d' : ℂ) = ((3 * d' : ℝ) : ℂ) by push_cast; rfl,
                _root_.Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            linarith
          obtain ⟨σ₁, hσ₁, t₁, ht₁, hγt₁⟩ :=
            _root_.Complex.exists_lineMap_mem_of_mem_jordanInside_of_notMem_jordanInside
              hΓ hd'_in h3_not
          obtain ⟨σ₂, hσ₂, t₂, ht₂, hγt₂⟩ :=
            _root_.Complex.exists_lineMap_mem_of_mem_jordanInside_of_notMem_jordanInside
              hΓ h0_in hneg3_not
          have hre₁ : d' ≤ (γ t₁).re := by
            rw [hγt₁, AffineMap.lineMap_apply_module]
            simp only [_root_.Complex.add_re, _root_.Complex.real_smul, _root_.Complex.mul_re,
              _root_.Complex.ofReal_re, _root_.Complex.ofReal_im, _root_.Complex.re_ofNat,
              _root_.Complex.im_ofNat]
            nlinarith [hσ₁.1, hσ₁.2, hd']
          have hre₂ : (γ t₂).re ≤ 0 := by
            rw [hγt₂, AffineMap.lineMap_apply_module]
            simp only [_root_.Complex.add_re, _root_.Complex.real_smul, _root_.Complex.neg_re,
              _root_.Complex.mul_re, _root_.Complex.ofReal_re, _root_.Complex.ofReal_im,
              _root_.Complex.re_ofNat, _root_.Complex.im_ofNat, _root_.Complex.zero_re,
              _root_.Complex.zero_im]
            nlinarith [hσ₂.1, hσ₂.2, hd']
          have hL_ge : 2 * d' ≤ L := by
            have hdist : d' ≤ dist (γ t₁) (γ t₂) :=
              (by rw [_root_.Complex.sub_re]; linarith : d' ≤ (γ t₁ - γ t₂).re).trans
                ((_root_.Complex.re_le_norm _).trans_eq (dist_eq_norm _ _).symm)
            linarith [_root_.Complex.two_mul_dist_le_toReal_eVariationOn_of_loop
              hrect hγ.2.1 ht₁ ht₂]
          calc (1 : ℝ≥0∞)
              ≤ ENNReal.ofReal (2 * d')⁻¹ * ENNReal.ofReal L := by
                rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
                exact ENNReal.one_le_ofReal.mpr ((le_inv_mul_iff₀ (by positivity)).mpr
                  (by linarith))
            _ = ∫⁻ s in Icc 0 L, ρ₂ (η s) := by
                rw [setLIntegral_congr_fun measurableSet_Icc fun s hs ↦
                  indicator_of_mem (mem_closedBall_zero_iff.mpr (hall s hs)) _,
                  setLIntegral_const, Real.volume_Icc, sub_zero]
            _ ≤ ∫⁻ s in Icc 0 L, ρ (η s) :=
                setLIntegral_mono' measurableSet_Icc fun s _ ↦
                  (le_max_left _ _).trans (le_max_right _ _)
        · -- Subcase 2b: loop exits `2 * d'`, apply Crossing Lemma on `[d', 2 * d']`
          push Not at hall
          obtain ⟨s₂, hs₂, hhi⟩ := hall
          have hvol := volume_crossing_loop_ge (by linarith : d' ≤ 2 * d') hφ_lip
            (by rw [hη_closed]) hs₀ hs₂ hlow hhi.le
          set E : Set ℝ := Icc 0 L ∩ (fun s ↦ ‖η s‖) ⁻¹' Icc d' (2 * d')
          have hE_meas : MeasurableSet E :=
            (hφ_lip.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
              isClosed_Icc).measurableSet
          calc (1 : ℝ≥0∞)
              = ENNReal.ofReal (2 * d')⁻¹ * ENNReal.ofReal (2 * (2 * d' - d')) := by
                rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
                have : (2 * d')⁻¹ * (2 * (2 * d' - d')) = 1 := by field_simp [hd'.ne']; ring
                rw [this, ENNReal.ofReal_one]
            _ ≤ ENNReal.ofReal (2 * d')⁻¹ * volume E := by gcongr
            _ = ∫⁻ _ in E, ENNReal.ofReal (2 * d')⁻¹ := by rw [setLIntegral_const]
            _ ≤ ∫⁻ s in E, ρ₂ (η s) := by
                refine setLIntegral_mono' hE_meas fun s hs ↦ ?_
                dsimp only [ρ₂]
                rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hs.2.2)]
            _ ≤ ∫⁻ s in Icc 0 L, ρ₂ (η s) :=
                lintegral_mono_set inter_subset_left
            _ ≤ ∫⁻ s in Icc 0 L, ρ (η s) :=
                setLIntegral_mono' measurableSet_Icc fun s _ ↦
                  (le_max_left _ _).trans (le_max_right _ _)
      · -- Case 3: loop hits `2 * R' ≤ ‖η s₀‖`; also hits `≤ R'` along `[0, -R']`, use `ρ₃`
        push Not at hlow
        have hhi : 2 * R' ≤ ‖η s₀‖ := hbad hlow
        obtain ⟨σ, hσ, t₁, ht₁, hγt₁⟩ :=
          _root_.Complex.exists_lineMap_mem_of_mem_jordanInside_of_notMem_jordanInside
            hΓ h0_in hnegR'_not
        have hγt₁_mem : γ t₁ ∈ η '' Icc 0 L := himg.symm ▸ mem_image_of_mem γ ht₁
        obtain ⟨s₁, hs₁, hηs₁⟩ := hγt₁_mem
        have hnorm_s₁ : ‖η s₁‖ ≤ R' := by
          rw [hηs₁, hγt₁, AffineMap.lineMap_apply_module]
          simp only [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hσ.1, norm_neg,
            _root_.Complex.norm_real, Real.norm_of_nonneg hR'.le]
          nlinarith [hσ.2, hR']
        have hvol := volume_crossing_loop_ge (by linarith : R' ≤ 2 * R') hφ_lip
          (by rw [hη_closed]) hs₁ hs₀ hnorm_s₁ hhi
        set E : Set ℝ := Icc 0 L ∩ (fun s ↦ ‖η s‖) ⁻¹' Icc R' (2 * R')
        have hE_meas : MeasurableSet E :=
          (hφ_lip.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
            isClosed_Icc).measurableSet
        calc (1 : ℝ≥0∞)
            = ENNReal.ofReal (2 * R')⁻¹ * ENNReal.ofReal (2 * (2 * R' - R')) := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
              have : (2 * R')⁻¹ * (2 * (2 * R' - R')) = 1 := by field_simp [hR'.ne']; ring
              rw [this, ENNReal.ofReal_one]
          _ ≤ ENNReal.ofReal (2 * R')⁻¹ * volume E := by gcongr
          _ = ∫⁻ _ in E, ENNReal.ofReal (2 * R')⁻¹ := by rw [setLIntegral_const]
          _ ≤ ∫⁻ s in E, ρ₃ (η s) := by
              refine setLIntegral_mono' hE_meas fun s hs ↦ ?_
              dsimp only [ρ₃]
              rw [indicator_of_mem (show η s ∈ S₃ from hs.2)]
          _ ≤ ∫⁻ s in Icc 0 L, ρ₃ (η s) :=
              lintegral_mono_set inter_subset_left
          _ ≤ ∫⁻ s in Icc 0 L, ρ (η s) :=
              setLIntegral_mono' measurableSet_Icc fun s _ ↦
                (le_max_right _ _).trans (le_max_right _ _)
  -- Compute L² upper bound for `ρ = max ρ₁ (max ρ₂ ρ₃)`
  have hpi_enn : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi :=
    (ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le).symm
  have hI₁_val : ∫⁻ z : ℂ, ρ₁ z ^ 2 =
      ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.log (2 * R' / d')) := by
    rw [← TauCeti.lintegral_circleLIntegral_eq_lintegral (hρ₁_meas.pow_const 2) 0]
    have hcirc : ∀ σ ∈ Ioi (0 : ℝ), TauCeti.circleLIntegral (fun z ↦ ρ₁ z ^ 2) 0 σ =
        (Ioo d' (2 * R')).indicator
          (fun σ ↦ ENNReal.ofReal (2 * Real.pi)⁻¹ * (ENNReal.ofReal σ)⁻¹) σ := by
      intro σ (hσ_pos : 0 < σ)
      by_cases hmem : σ ∈ Ioo d' (2 * R')
      · rw [indicator_of_mem hmem, TauCeti.circleLIntegral_congr 0 σ (h := fun _ ↦
            ENNReal.ofReal ((2 * Real.pi * σ)⁻¹ ^ 2)) fun _ z hz ↦ by
          have hzn : ‖z‖ = σ := mem_sphere_zero_iff_norm.mp hz
          dsimp only [ρ₁]
          rw [indicator_of_mem (show z ∈ _root_.Complex.openAnnulusZero d' (2 * R') from
              ⟨hzn ▸ hmem.1, hzn ▸ hmem.2⟩),
            hzn, ← ENNReal.ofReal_pow (inv_nonneg.mpr (by positivity))],
          TauCeti.circleLIntegral_const, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_inv_of_pos hσ_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
        congr 1; field_simp [Real.two_pi_pos.ne', hσ_pos.ne']
      · rw [indicator_of_notMem hmem, TauCeti.circleLIntegral_congr 0 σ (h := 0) fun _ z hz ↦ by
          simp [ρ₁, show z ∉ _root_.Complex.openAnnulusZero d' (2 * R') from fun hzA ↦
            hmem ⟨mem_sphere_zero_iff_norm.mp hz ▸ hzA.1,
              mem_sphere_zero_iff_norm.mp hz ▸ hzA.2⟩], TauCeti.circleLIntegral_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcirc, setLIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_left fun x (hx : x ∈ Ioo d' (2 * R')) ↦ hd'.trans hx.1,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      _root_.Complex.lintegral_inv_ofReal_Ioo_eq_log hd' h2R',
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le), one_div]
  have hI₂_val : ∫⁻ z : ℂ, ρ₂ z ^ 2 = ENNReal.ofReal Real.pi := by
    have hsq : ∀ z : ℂ, ρ₂ z ^ 2 =
        (closedBall (0 : ℂ) (2 * d')).indicator
          (fun _ ↦ ENNReal.ofReal ((2 * d')⁻¹ ^ 2)) z := fun z ↦ by
      by_cases hz : z ∈ closedBall (0 : ℂ) (2 * d')
      · dsimp only [ρ₂]
        rw [indicator_of_mem hz, indicator_of_mem hz,
          ← ENNReal.ofReal_pow (inv_nonneg.mpr (by positivity))]
      · simp [ρ₂, hz]
    simp_rw [hsq]
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const,
      _root_.Complex.volume_closedBall, hpi_enn, ← ENNReal.ofReal_pow (by positivity),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hd'.ne']
  have hI₃_le : ∫⁻ z : ℂ, ρ₃ z ^ 2 ≤ ENNReal.ofReal Real.pi := by
    have hsq : ∀ z : ℂ, ρ₃ z ^ 2 =
        S₃.indicator (fun _ ↦ ENNReal.ofReal ((2 * R')⁻¹ ^ 2)) z := fun z ↦ by
      by_cases hz : z ∈ S₃
      · dsimp only [ρ₃]
        rw [indicator_of_mem hz, indicator_of_mem hz,
          ← ENNReal.ofReal_pow (inv_nonneg.mpr (by positivity))]
      · simp [ρ₃, hz]
    simp_rw [hsq]
    rw [lintegral_indicator hS₃_meas, setLIntegral_const]
    have hS₃_sub : S₃ ⊆ closedBall (0 : ℂ) (2 * R') := fun z hz ↦
      mem_closedBall_zero_iff.mpr hz.2
    calc ENNReal.ofReal ((2 * R')⁻¹ ^ 2) * volume S₃
        ≤ ENNReal.ofReal ((2 * R')⁻¹ ^ 2) * volume (closedBall (0 : ℂ) (2 * R')) := by gcongr
      _ = ENNReal.ofReal Real.pi := by
          rw [_root_.Complex.volume_closedBall, hpi_enn, ← ENNReal.ofReal_pow (by positivity),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [hR'.ne']
  have hlog_nn : 0 ≤ (1 / (2 * Real.pi)) * Real.log (2 * R' / d') :=
    mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hd').mpr h2R'.le))
  refine (sInf_le (mem_image_of_mem _ hρ_adm)).trans ?_
  simp_rw [show ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 from fun x ↦ by simp]
  have hpt : ∀ z : ℂ, ρ z ^ 2 ≤ ρ₁ z ^ 2 + (ρ₂ z ^ 2 + ρ₃ z ^ 2) := fun z ↦
    (max_sq_le_add_sq _ _).trans (add_le_add le_rfl (max_sq_le_add_sq _ _))
  calc ∫⁻ z : ℂ, ρ z ^ 2
      ≤ ∫⁻ z : ℂ, (ρ₁ z ^ 2 + (ρ₂ z ^ 2 + ρ₃ z ^ 2)) := lintegral_mono hpt
    _ = (∫⁻ z : ℂ, ρ₁ z ^ 2) + ((∫⁻ z : ℂ, ρ₂ z ^ 2) + (∫⁻ z : ℂ, ρ₃ z ^ 2)) := by
        rw [lintegral_add_left (hρ₁_meas.pow_const 2),
          lintegral_add_left (hρ₂_meas.pow_const 2)]
    _ ≤ ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.log (2 * R' / d')) +
          (ENNReal.ofReal Real.pi + ENNReal.ofReal Real.pi) := by
        rw [hI₁_val, hI₂_val]; gcongr
    _ = ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.log (2 * R' / d') + 2 * Real.pi) := by
        rw [← ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le,
          ← ENNReal.ofReal_add hlog_nn (by positivity), two_mul]

/-! ### 4. Main Logarithmic Bound for $C^1$ Beltrami Homeomorphisms -/

/-- **Logarithmic annulus modulus comparison for $C^1$ Beltrami homeomorphisms**:
if $\Phi : \mathbb{C} \simeq_t \mathbb{C}$ is a global $C^1$ homeomorphism with Wirtinger
derivative `wirtingerCLM (a z) (μ z * a z)` satisfying `a z ≠ 0` and `‖μ z‖ ≤ (K - 1) / (K + 1)`,
mapping $0 \mapsto 0$, $R \mapsto R'$, and $R^{-1} \mapsto (R')^{-1}$ with
$1 / \sqrt{2} < R, R' < 1$, then
$$
\frac{1}{K} \log\frac{R^2}{1 - R^2} \le \log\frac{2 (R')^2}{1 - (R')^2} + 4\pi^2.
$$ -/
theorem log_div_one_sub_sq_le_of_c1_symmetric
    {K R R' : ℝ} {Φ : ℂ ≃ₜ ℂ} {a μ : ℂ → ℂ}
    (hK : 1 ≤ K) (hR : 1 / Real.sqrt 2 < R) (hR1 : R < 1)
    (hR' : 1 / Real.sqrt 2 < R') (hR'1 : R' < 1)
    (hcd : ContDiff ℝ 1 Φ)
    (hderiv : ∀ z : ℂ,
      HasFDerivAt Φ (_root_.Complex.AhlforsBers.wirtingerCLM (a z) (μ z * a z)) z)
    (ha_ne : ∀ z : ℂ, a z ≠ 0)
    (hμ : ∀ z : ℂ, ‖μ z‖ ≤ (K - 1) / (K + 1))
    (hΦ0 : Φ 0 = 0) (hΦR : Φ R = R') (hΦinv : Φ (R⁻¹ : ℝ) = (R'⁻¹ : ℝ)) :
    (1 / K) * Real.log (R ^ 2 / (1 - R ^ 2)) ≤
      Real.log (2 * R' ^ 2 / (1 - R' ^ 2)) + 4 * Real.pi ^ 2 := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hK1 : 0 < K + 1 := by linarith
  have hR_pos : 0 < R := lt_trans (by positivity) hR
  have hR'_pos : 0 < R' := lt_trans (by positivity) hR'
  have hR_sq : 1 / 2 < R ^ 2 := by
    have h1 : (1 / Real.sqrt 2) ^ 2 < R ^ 2 :=
      sq_lt_sq' (by linarith [hR_pos, (by positivity : (0 : ℝ) < 1 / Real.sqrt 2)]) hR
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
    exact h1
  have hR'_sq : 1 / 2 < R' ^ 2 := by
    have h1 : (1 / Real.sqrt 2) ^ 2 < R' ^ 2 :=
      sq_lt_sq' (by linarith [hR'_pos, (by positivity : (0 : ℝ) < 1 / Real.sqrt 2)]) hR'
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
    exact h1
  set d : ℝ := R⁻¹ - R
  set d' : ℝ := R'⁻¹ - R'
  have hd_eq : d = (1 - R ^ 2) / R := by dsimp only [d]; field_simp [hR_pos.ne']
  have hd'_eq : d' = (1 - R' ^ 2) / R' := by dsimp only [d']; field_simp [hR'_pos.ne']
  have hd_pos : 0 < d := by rw [hd_eq]; exact div_pos (by nlinarith) hR_pos
  have hd_lt : d < R := by rw [hd_eq, div_lt_iff₀ hR_pos]; nlinarith
  have hd'_pos : 0 < d' := by rw [hd'_eq]; exact div_pos (by nlinarith) hR'_pos
  have hd'_lt : d' < R' := by rw [hd'_eq, div_lt_iff₀ hR'_pos]; nlinarith
  let F : ℂ ≃ₜ ℂ :=
    ((Homeomorph.addRight (R : ℂ)).trans Φ).trans (Homeomorph.subRight (R' : ℂ))
  have hF_apply : ∀ z : ℂ, F z = Φ (z + R) - R' := fun _ ↦ rfl
  have hF0 : F 0 = 0 := by rw [hF_apply, zero_add, hΦR, sub_self]
  have hFd : F d = d' := by
    rw [hF_apply]
    have hadd : (d : ℂ) + (R : ℂ) = ((R⁻¹ : ℝ) : ℂ) := by
      dsimp only [d]; push_cast; ring
    rw [hadd, hΦinv]
    dsimp only [d']; push_cast; ring
  have hFR : F (-R) = -R' := by
    rw [hF_apply]
    have hadd : (-(R : ℂ)) + (R : ℂ) = 0 := neg_add_cancel _
    rw [hadd, hΦ0, zero_sub]
  -- Conjugate `F` to `EuclideanSpace ℝ (Fin 2)` via `orthonormalBasisOneI.repr`
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := _root_.Complex.orthonormalBasisOneI.repr
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ ι (F (ι.symm x))
  have hμ_lt : ∀ z : ℂ, ‖μ z‖ < 1 := fun z ↦
    lt_of_le_of_lt (hμ z) ((div_lt_one hK1).mpr (by linarith))
  let df : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun x ↦
      ι.symm.toContinuousLinearEquiv.trans
        ((wirtingerCLE (a (ι.symm x + R)) (μ (ι.symm x + R))
          (ha_ne (ι.symm x + R)) (hμ_lt (ι.symm x + R))).trans
            ι.toContinuousLinearEquiv)
  have hf_cd : ContDiffOn ℝ 1 f univ := by
    have hF_cd : ContDiff ℝ 1 F := by
      change ContDiff ℝ 1 fun z : ℂ ↦ Φ (z + R) - R'
      exact (hcd.comp (contDiff_id.add contDiff_const)).sub contDiff_const
    exact (ι.toContinuousLinearEquiv.contDiff.comp
      (hF_cd.comp ι.symm.toContinuousLinearEquiv.contDiff)).contDiffOn
  have hdf : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))),
      HasFDerivAt f (df x : _ →L[ℝ] _) x := fun x _ ↦ by
    have h1 : HasFDerivAt (fun z : ℂ ↦ z + (R : ℂ)) (ContinuousLinearMap.id ℝ ℂ) (ι.symm x) :=
      (hasFDerivAt_id (ι.symm x)).add_const (R : ℂ)
    have h2 : HasFDerivAt (fun z : ℂ ↦ Φ (z + R))
        (_root_.Complex.AhlforsBers.wirtingerCLM (a (ι.symm x + R))
          (μ (ι.symm x + R) * a (ι.symm x + R))) (ι.symm x) := by
      have hc := (hderiv (ι.symm x + R)).comp (ι.symm x) h1
      rw [ContinuousLinearMap.comp_id] at hc
      exact hc
    have h3 : HasFDerivAt F
        (_root_.Complex.AhlforsBers.wirtingerCLM (a (ι.symm x + R))
          (μ (ι.symm x + R) * a (ι.symm x + R))) (ι.symm x) :=
      h2.sub_const (R' : ℂ)
    have h4 : HasFDerivAt (fun y ↦ ι (F (ι.symm y)))
        ((ι.toContinuousLinearMap.comp
          (_root_.Complex.AhlforsBers.wirtingerCLM (a (ι.symm x + R))
            (μ (ι.symm x + R) * a (ι.symm x + R)))).comp ι.symm.toContinuousLinearMap) x :=
      (ι.hasFDerivAt.comp (ι.symm x) h3).comp x ι.symm.hasFDerivAt
    exact h4
  have hbij : BijOn f univ univ := by
    refine ⟨mapsTo_univ _ _, ?_, ?_⟩
    · intro x _ y _ hxy
      exact ι.symm.injective (F.injective (ι.injective hxy))
    · intro y _
      exact ⟨ι (F.symm (ι.symm y)), trivial, by simp [f]⟩
  have hdil : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), (df x).outerDilatation ≤ K :=
    fun x _ ↦ wirtingerCLE_outerDilatation_le hK (ha_ne _) (hμ _)
  set Γ₀ : Set (ℝ → ℂ) :=
    _root_.Complex.annulusSeparatingCurves (_root_.Complex.openAnnulusZero d R)
  have hmod_le :
      _root_.Complex.annulusModulusExt (_root_.Complex.openAnnulusZero d R) ≤
        ENNReal.ofReal K *
          _root_.Complex.annulusModulusExt (F '' _root_.Complex.openAnnulusZero d R) := by
    have hpush_eq : Metric.pushforwardCurveFamily f (Metric.pushforwardCurveFamily ι Γ₀) =
        Metric.pushforwardCurveFamily ι (Metric.pushforwardCurveFamily F Γ₀) := by
      ext η; constructor
      · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
        refine ⟨F ∘ γ, ⟨γ, hγ, rfl⟩, ?_⟩
        funext t; simp [f]
      · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
        refine ⟨ι ∘ γ, ⟨γ, hγ, rfl⟩, ?_⟩
        funext t; simp [f]
    have hqc := conformalModulusExt_le_mul_of_contDiffOn (n := 2) zero_lt_two
      isOpen_univ isOpen_univ hbij hf_cd hdf hK hdil
      (Γ := Metric.pushforwardCurveFamily ι Γ₀) (fun _ _ _ _ ↦ trivial)
    rw [conformalModulusExt_pushforward_orthonormalBasisOneI, hpush_eq,
      conformalModulusExt_pushforward_orthonormalBasisOneI] at hqc
    have hsub := _root_.Complex.pushforwardCurveFamily_annulusSeparatingCurves_subset
      (U := univ) hd_pos hd_lt (subset_univ _) F.continuous.continuousOn F.injective.injOn
    exact hqc.trans (by gcongr; exact curvePModulus_mono volume 2 hsub)
  have hleft_val := _root_.Complex.annulusModulusExt_openAnnulusZero hd_pos hd_lt
  have hright_le := annulusModulusExt_image_le hd_pos hd_lt hd'_pos hd'_lt hF0 hFd hFR
  have hcomb :
      ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.log (R / d)) ≤
        ENNReal.ofReal (K * ((1 / (2 * Real.pi)) * Real.log (2 * R' / d') + 2 * Real.pi)) := by
    rw [ENNReal.ofReal_mul hK_pos.le, ← hleft_val]
    exact hmod_le.trans (by gcongr)
  have hlog_R' : 0 ≤ (1 / (2 * Real.pi)) * Real.log (2 * R' / d') + 2 * Real.pi := by
    have h1 : 0 ≤ Real.log (2 * R' / d') :=
      Real.log_nonneg ((one_le_div hd'_pos).mpr (by linarith))
    positivity
  have hreal : (1 / (2 * Real.pi)) * Real.log (R / d) ≤
      K * ((1 / (2 * Real.pi)) * Real.log (2 * R' / d') + 2 * Real.pi) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK_pos.le hlog_R')).mp hcomb
  have hratio : R / d = R ^ 2 / (1 - R ^ 2) := by
    rw [hd_eq]; field_simp [hR_pos.ne', (by nlinarith : (1 : ℝ) - R ^ 2 ≠ 0)]
  have hratio' : 2 * R' / d' = 2 * R' ^ 2 / (1 - R' ^ 2) := by
    rw [hd'_eq]; field_simp [hR'_pos.ne', (by nlinarith : (1 : ℝ) - R' ^ 2 ≠ 0)]
  rw [hratio, hratio'] at hreal
  have hmul := mul_le_mul_of_nonneg_left hreal (div_nonneg Real.two_pi_pos.le hK_pos.le)
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hL_simp : (2 * Real.pi / K) * ((1 / (2 * Real.pi)) * Real.log (R ^ 2 / (1 - R ^ 2))) =
      (1 / K) * Real.log (R ^ 2 / (1 - R ^ 2)) := by
    field_simp [hK_pos.ne', h2pi_ne]
  have hR_simp : (2 * Real.pi / K) *
      (K * ((1 / (2 * Real.pi)) * Real.log (2 * R' ^ 2 / (1 - R' ^ 2)) + 2 * Real.pi)) =
      Real.log (2 * R' ^ 2 / (1 - R' ^ 2)) + 4 * Real.pi ^ 2 := by
    field_simp [hK_pos.ne', h2pi_ne]
    ring
  linarith

end PaperLib.Complex
