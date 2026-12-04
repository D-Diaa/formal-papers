module

public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import PaperLib.Analysis.HarmonicAnalysis.LittlewoodPaley.Kernel
public import PaperLib.Analysis.SectorialCalculus.PosMulHaar

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Hilbert-Valued Littlewood–Paley Standard Calderón–Zygmund Kernels

On a finite-dimensional real inner product space `E`, every Littlewood–Paley kernel `ψ : E → ℝ`
of decay exponent `δ > 0` and Hölder exponent `γ > 0` induces two Hilbert-valued Calderón–Zygmund
standard kernels:

1. `lpKernelRep`: canonical Borel strongly measurable representative of `ψ`.
2. `lpGKernel ψ : E → E → (ℝ →L[ℝ] Lp ℝ 2 posMulHaar)`, proved to be a standard Calderón–Zygmund
   kernel of smoothness exponent `γ` (`IsLittlewoodPaleyKernel.isStandardCZKernel_lpGKernel`).
3. `lpSKernel ψ : E → E → (ℝ →L[ℝ] Lp ℝ 2 (lusinConeMeasure E))`, proved to be a standard
   Calderón–Zygmund kernel of smoothness exponent `min γ (1 / 2)`
   (`IsLittlewoodPaleyKernel.isStandardCZKernel_lpSKernel`).

## Main declarations

* `MeasureTheory.lpKernelRep`, `MeasureTheory.lpKernelRep_def`,
  `MeasureTheory.stronglyMeasurable_lpKernelRep`,
  `MeasureTheory.lpKernelRep_eq_of_stronglyMeasurable`
* `MeasureTheory.lpGKernel`, `MeasureTheory.lpGKernel_def`, `MeasureTheory.lpGKernel_diag`,
  `MeasureTheory.IsLittlewoodPaleyKernel.memLp_lpDilate_posMulHaar`,
  `MeasureTheory.lpGKernel_ae_apply`,
  `MeasureTheory.IsLittlewoodPaleyKernel.isStandardCZKernel_lpGKernel`
* `MeasureTheory.lpSKernel`, `MeasureTheory.lpSKernel_def`, `MeasureTheory.lpSKernel_diag`,
  `MeasureTheory.IsLittlewoodPaleyKernel.memLp_lpDilate_lusinCone`,
  `MeasureTheory.lpSKernel_ae_apply`,
  `MeasureTheory.IsLittlewoodPaleyKernel.isStandardCZKernel_lpSKernel`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

section Helpers

private lemma rpow_sq_eq {x : ℝ} (hx : 0 ≤ x) (e : ℝ) : (x ^ e) ^ 2 = x ^ (2 * e) := by
  rw [← Real.rpow_natCast (x ^ e) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

private lemma sq_le_div_rpow_sq {f N C e : ℝ} (hC : 0 < C) (h : |f| ≤ N / C ^ e) :
    f ^ 2 ≤ N ^ 2 * C ^ (-2 * e) := by
  rw [← sq_abs f]; refine (sq_le_sq' (by linarith [abs_nonneg f]) h).trans_eq ?_
  rw [div_pow, rpow_sq_eq hC.le e, div_eq_mul_inv, ← Real.rpow_neg hC.le,
    show -(2 * e) = -2 * e by ring]

private lemma lintegral_Ioi_split_le {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ≥0∞} {a b : ℝ≥0∞}
    (h1 : ∫⁻ t in Set.Ioc 0 R, f t ∂volume ≤ a) (h2 : ∫⁻ t in Set.Ioi R, f t ∂volume ≤ b) :
    ∫⁻ t in Set.Ioi (0 : ℝ), f t ∂volume ≤ a + b := by
  have hu : Set.Ioc (0 : ℝ) R ∪ Set.Ioi R = Set.Ioi 0 := Set.ext fun t ↦
    ⟨fun h ↦ h.elim (fun hx ↦ hx.1) hR.trans,
      fun ht ↦ (le_or_gt t R).elim (fun h ↦ Or.inl ⟨ht, h⟩) Or.inr⟩
  rw [← hu, lintegral_union measurableSet_Ioi
    (Set.disjoint_left.mpr fun _ (hx1 : 0 < _ ∧ _ ≤ R) (hx2 : R < _) ↦ not_lt.mpr hx1.2 hx2)]
  exact add_le_add h1 h2

private lemma rpow_half_sq_mul_rpow_neg_two_mul {K c d m : ℝ}
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hd : 0 < d) :
    (K ^ 2 * c * d ^ (-2 * m)) ^ (1 / 2 : ℝ) = K * Real.sqrt c * d ^ (-m) := by
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (sq_nonneg K) hc,
    ← Real.rpow_natCast K 2, ← Real.rpow_mul hK, ← Real.rpow_mul hd.le, Real.sqrt_eq_rpow]
  simp only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, show -2 * m * (1 / 2) = -m by ring]

private lemma div_rpow_neg_eq {d c m : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) :
    (d / c) ^ (-m) = c ^ m * d ^ (-m) := by
  rw [Real.div_rpow hd hc, div_eq_mul_inv, ← Real.rpow_neg hc, neg_neg, mul_comm]

private lemma rpow_mul_neg_rpow_le_of_le {r d a b m : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hrd : r ≤ d)
    (hab : b ≤ a) (hb : 0 < b) : r ^ a * d ^ (-(m + a)) ≤ r ^ b * d ^ (-(m + b)) := by
  rcases eq_or_lt_of_le hr with rfl | hr0
  · simp [Real.zero_rpow (by linarith), Real.zero_rpow hb.ne']
  have hrw (e : ℝ) : r ^ e * d ^ (-(m + e)) = d ^ (-m) * (r / d) ^ e := by
    rw [Real.div_rpow hr0.le hd.le, div_eq_mul_inv, ← Real.rpow_neg hd.le,
      show -(m + e) = -m + -e by ring, Real.rpow_add hd]; ring
  rw [hrw a, hrw b]; exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hd).mpr hrd) hab)
    (Real.rpow_nonneg hd.le _)

private lemma lintegral_Ioc_rpow_of_neg_one_lt {a d : ℝ} (ha : -1 < a) (hd : 0 < d) :
    ∫⁻ t in Set.Ioc (0 : ℝ) d, ENNReal.ofReal (t ^ a) =
      ENNReal.ofReal (d ^ (a + 1) / (a + 1)) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).mp
    (intervalIntegral.intervalIntegrable_rpow' ha)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) d)] (fun t : ℝ ↦ t ^ a) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hd.le,
    integral_rpow (Or.inl ha), Real.zero_rpow (by linarith), sub_zero]

private lemma lintegral_Ioi_rpow_of_lt_neg_one {a d : ℝ} (ha : a < -1) (hd : 0 < d) :
    ∫⁻ t in Set.Ioi d, ENNReal.ofReal (t ^ a) = ENNReal.ofReal (d ^ (a + 1) / (-(a + 1))) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi d)] (fun t : ℝ ↦ t ^ a) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ Real.rpow_nonneg (hd.trans ht).le _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt ha hd) hnn,
    integral_Ioi_rpow_of_lt ha hd, div_neg]; congr 1; ring

private lemma norm_smulRight_id_real {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : H) : ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v‖ = ‖v‖ :=
  ContinuousLinearMap.opNorm_eq_of_bounds (norm_nonneg v) (fun r ↦ by
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, mul_comm]) (fun _ _ h ↦ by simpa using h 1)

private lemma eLpNorm_two_real_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ a, ENNReal.ofReal (f a ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, one_div]; congr 1; refine lintegral_congr fun a ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
    Real.rpow_two, sq_abs]

private lemma norm_smulRight_toLp_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) {K c d p : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hd : 0 < d)
    (hbd : ∫⁻ a, ENNReal.ofReal (f a ^ 2) ∂μ ≤ ENNReal.ofReal (K ^ 2 * c * d ^ (-2 * p))) :
    ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (hf.toLp f)‖ ≤
      K * Real.sqrt c * d ^ (-p) := by
  rw [norm_smulRight_id_real, Lp.norm_toLp, eLpNorm_two_real_eq hf.aestronglyMeasurable]
  have hr : (∫⁻ a, ENNReal.ofReal (f a ^ 2) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (K * Real.sqrt c * d ^ (-p)) := by
    refine (ENNReal.rpow_le_rpow hbd (by positivity : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      rpow_half_sq_mul_rpow_neg_two_mul hK hc hd]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hr

private lemma smulRight_sub_toLp {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f₁ f₂ : α → ℝ} (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) :
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (hf₁.toLp _) -
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (hf₂.toLp _) =
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ((hf₁.sub hf₂).toLp _) :=
  ContinuousLinearMap.ext fun r ↦ by
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [← smul_sub, (hf₁.toLp_sub hf₂).symm]

private lemma lintegral_posMulHaar_rpow_div_add_rpow_sq_le
    {K a b d : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d) :
    ∫⁻ t, ENNReal.ofReal ((K * t ^ a / (t + d) ^ b) ^ 2) ∂posMulHaar ≤
      ENNReal.ofReal (K ^ 2 * (1 / (2 * a) + 1 / (2 * (b - a))) * d ^ (2 * (a - b))) := by
  have hpt {t : ℝ} (ht0 : 0 < t) :
      ENNReal.ofReal ((K * t ^ a / (t + d) ^ b) ^ 2) * ENNReal.ofReal t⁻¹ =
        ENNReal.ofReal (K ^ 2) * ENNReal.ofReal ((t + d) ^ (-2 * b) * t ^ (2 * a - 1)) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg K)]; congr 1
    rw [div_pow, mul_pow, rpow_sq_eq ht0.le a, rpow_sq_eq (by positivity) b, div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), show -(2 * b) = -2 * b by ring, ← Real.rpow_neg_one]
    calc K ^ 2 * t ^ (2 * a) * (t + d) ^ (-2 * b) * t ^ (-1 : ℝ)
        = K ^ 2 * ((t + d) ^ (-2 * b) * (t ^ (2 * a) * t ^ (-1 : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add ht0, show 2 * a + (-1 : ℝ) = 2 * a - 1 by ring]
  have h1 : ∫⁻ t in Set.Ioc 0 d, ENNReal.ofReal ((K * t ^ a / (t + d) ^ b) ^ 2) ∂posMulHaar ≤
      ENNReal.ofReal (K ^ 2 * (1 / (2 * a)) * d ^ (2 * (a - b))) := by
    rw [setLIntegral_posMulHaar measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    refine (setLIntegral_mono' measurableSet_Ioc
      (g := fun t ↦ ENNReal.ofReal (K ^ 2 * d ^ (-2 * b)) * ENNReal.ofReal (t ^ (2 * a - 1)))
      fun t ht ↦ ?_).trans_eq ?_
    · rw [hpt ht.1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      have hd0 := Real.rpow_le_rpow_of_nonpos hd (by linarith [ht.1] : d ≤ t + d)
        (by linarith : -2 * b ≤ 0)
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_assoc (K ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd0 (sq_nonneg K)) (Real.rpow_nonneg ht.1.le _)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_Ioc_rpow_of_neg_one_lt (by linarith) hd, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [div_eq_mul_inv, ← mul_assoc _ (d ^ (2 * a - 1 + 1)),
        mul_assoc (K ^ 2) (d ^ (-2 * b)), ← Real.rpow_add hd,
        (show -2 * b + (2 * a - 1 + 1) = 2 * (a - b) by ring)]; ring
  have h2 : ∫⁻ t in Set.Ioi d, ENNReal.ofReal ((K * t ^ a / (t + d) ^ b) ^ 2) ∂posMulHaar ≤
      ENNReal.ofReal (K ^ 2 * (1 / (2 * (b - a))) * d ^ (2 * (a - b))) := by
    rw [setLIntegral_posMulHaar measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hd.le)]
    refine (setLIntegral_mono' measurableSet_Ioi
      (g := fun t ↦ ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (t ^ (2 * (a - b) - 1)))
      fun t ht ↦ ?_).trans_eq ?_
    · have ht0 : 0 < t := hd.trans ht; rw [hpt ht0]
      have ht_le := Real.rpow_le_rpow_of_nonpos ht0 (by linarith : t ≤ t + d)
        (by linarith : -2 * b ≤ 0)
      refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
      exact (mul_le_mul_of_nonneg_right ht_le (by positivity)).trans_eq
        (by rw [← Real.rpow_add ht0]; congr 1; ring)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_Ioi_rpow_of_lt_neg_one (by linarith) hd, ← ENNReal.ofReal_mul (sq_nonneg K)]
      congr 1; rw [show 2 * (a - b) - 1 + 1 = 2 * (a - b) by ring]; ring
  have hae : (Set.Ioc (0 : ℝ) d ∪ Set.Ioi d) =ᵐ[posMulHaar] Set.univ := by
    rw [ae_eq_univ]
    exact ae_pos_posMulHaar.mono fun t ht ↦ (le_or_gt t d).elim (fun h ↦ Or.inl ⟨ht, h⟩) Or.inr
  rw [← setLIntegral_univ, ← setLIntegral_congr hae,
    lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  exact (add_le_add h1 h2).trans_eq <| by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma isStandardCZKernel_of_sub_zero {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G]
    {K : E → E → G} {c C₀ Cc : ℝ≥0} {γ : ℝ} (hc : 2 ≤ c) (hγ : 0 < γ)
    (hdiag : ∀ x, K x x = 0) (hshift : ∀ x y, K x y = K (x - y) 0)
    (hsize : ∀ x y, x ≠ y → ‖K x y‖ ≤ C₀ * dist x y ^ (-(finrank ℝ E : ℝ)))
    (hsub : ∀ u u', (c : ℝ) * ‖u - u'‖ < ‖u'‖ →
      ‖K u 0 - K u' 0‖ ≤ Cc * (‖u - u'‖ ^ γ * ‖u'‖ ^ (-((finrank ℝ E : ℝ) + γ)))) :
    IsStandardCZKernel K C₀ (Cc + 2 * C₀ * c ^ ((finrank ℝ E : ℝ) + γ)) γ := by
  set n : ℝ := (finrank ℝ E : ℝ); have hn : 0 ≤ n := Nat.cast_nonneg _
  set C : ℝ≥0 := Cc + 2 * C₀ * c ^ (n + γ)
  have hs_c2 (x y y' : E) (h : (c : ℝ≥0) * dist y y' < dist x y') :
      ‖K x y - K x y'‖ ≤ Cc * (dist y y' ^ γ * dist x y' ^ (-(n + γ))) := by
    rw [dist_comm y y'] at h ⊢; rw [hshift x y, hshift x y']; simp only [dist_eq_norm] at h ⊢
    rw [show y' - y = (x - y) - (x - y') by abel] at h ⊢; exact hsub _ _ h
  have hs_c1 (x x' y : E) (h : (c : ℝ≥0) * dist x x' < dist x' y) :
      ‖K x y - K x' y‖ ≤ Cc * (dist x x' ^ γ * dist x' y ^ (-(n + γ))) := by
    rw [hshift x y, hshift x' y]; simp only [dist_eq_norm] at h ⊢
    rw [show x - x' = (x - y) - (x' - y) by abel] at h ⊢; exact hsub _ _ h
  have hs₂ (x y y' : E) (h : 2 * dist y y' < dist x y') :=
    TauCeti.norm_sub_le_mul_rpow_of_norm_le_mul_rpow hn (by positivity) hc
      (fun a b hd ↦ hsize a b (dist_pos.mp hd)) hs_c2 h
  have hs₁ (x x' y : E) (h : 2 * dist x x' < dist x' y) :
      ‖K x y - K x' y‖ ≤ C * (dist x x' ^ γ * dist x' y ^ (-(n + γ))) := by
    rw [dist_comm x' y]; exact TauCeti.norm_sub_le_mul_rpow_of_norm_le_mul_rpow
      (K := fun a b ↦ K b a) hn (by positivity) hc
      (fun a b hd ↦ by rw [dist_comm] at hd ⊢; exact hsize b a (dist_pos.mp hd))
      (fun a b b' h4 ↦ by rw [dist_comm a b'] at h4 ⊢; exact hs_c1 b b' a h4)
      (x := y) (y := x) (y' := x') (by rw [dist_comm y x']; exact h)
  have hcont : ContinuousOn (Function.uncurry K) {p : E × E | p.1 ≠ p.2} := by
    intro ⟨x₀, y₀⟩ hp₀; set d := dist x₀ y₀; have hd : 0 < d := dist_pos.mpr hp₀
    rw [continuousWithinAt_iff_continuousAt
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hp₀), Metric.continuousAt_iff]
    intro ε hε; let M : ℝ := (C : ℝ) * (d ^ (-(n + γ)) + (3 * d / 4) ^ (-(n + γ))) + 1
    have hM : 0 < M := by positivity
    refine ⟨min (d / 4) ((ε / (2 * M)) ^ γ⁻¹),
      lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _), fun {p} hp ↦ ?_⟩
    rcases p with ⟨x, y⟩
    have hx1 : dist x x₀ < d / 4 := ((le_max_left _ _).trans_lt hp).trans_le (min_le_left _ _)
    have hy1 : dist y y₀ < d / 4 := ((le_max_right _ _).trans_lt hp).trans_le (min_le_left _ _)
    have hxy0 : 3 * d / 4 < dist x y₀ := by
      have := dist_triangle x₀ x y₀; rw [dist_comm x₀ x] at this; linarith
    have hrp {a b : E} (h : dist a b < (ε / (2 * M)) ^ γ⁻¹) : dist a b ^ γ ≤ ε / (2 * M) :=
      (Real.rpow_le_rpow dist_nonneg h.le hγ.le).trans_eq
        (Real.rpow_inv_rpow (by positivity) hγ.ne')
    have hpx := hrp (((le_max_left _ _).trans_lt hp).trans_le (min_le_right _ _))
    have hpy := hrp (((le_max_right _ _).trans_lt hp).trans_le (min_le_right _ _))
    have h2' : dist x y₀ ^ (-(n + γ)) ≤ (3 * d / 4) ^ (-(n + γ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hxy0.le (by linarith)
    change dist (K x y) (K x₀ y₀) < ε; rw [dist_eq_norm]
    calc ‖K x y - K x₀ y₀‖ ≤ ‖K x y - K x y₀‖ + ‖K x y₀ - K x₀ y₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (C : ℝ) * (dist y y₀ ^ γ * dist x y₀ ^ (-(n + γ))) +
            (C : ℝ) * (dist x x₀ ^ γ * d ^ (-(n + γ))) :=
          add_le_add (hs₂ x y y₀ (by linarith)) (hs₁ x x₀ y₀ (by linarith))
      _ ≤ (C : ℝ) * (ε / (2 * M) * (3 * d / 4) ^ (-(n + γ))) +
            (C : ℝ) * (ε / (2 * M) * d ^ (-(n + γ))) := by gcongr
      _ = ((C : ℝ) * (d ^ (-(n + γ)) + (3 * d / 4) ^ (-(n + γ)))) * (ε / (2 * M)) := by ring
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have h2 : {p : E × E | p.1 ≠ p.2}ᶜ.domRestrict (Function.uncurry K) = 0 := by
    ext ⟨⟨x, y⟩, h⟩; dsimp [Set.domRestrict]; rw [show x = y from not_not.mp h, hdiag]
  exact ⟨inferInstance, stronglyMeasurable_of_restrict_of_restrict_compl
    (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
    (continuousOn_iff_continuous_domRestrict.mp hcont).stronglyMeasurable
    (h2 ▸ stronglyMeasurable_const), hγ, hsize, hs₂, hs₁⟩

end Helpers

/-! ### Hilbert-Valued Standard Calderón–Zygmund Kernels `lpGKernel` and `lpSKernel` -/

section StandardKernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Canonical Borel measurable representative of `ψ : E → ℝ` (equal to `ψ` everywhere whenever `ψ`
is `StronglyMeasurable`). -/
def lpKernelRep (ψ : E → ℝ) : E → ℝ :=
  @dite _ (StronglyMeasurable ψ) (Classical.propDecidable _) (fun _ ↦ ψ)
    fun _ ↦ @dite _ (AEStronglyMeasurable ψ volume) (Classical.propDecidable _)
      (fun h ↦ h.mk ψ) fun _ ↦ 0

/-- Definitional unfolding of `MeasureTheory.lpKernelRep`. -/
theorem lpKernelRep_def (ψ : E → ℝ) : lpKernelRep ψ =
    @dite _ (StronglyMeasurable ψ) (Classical.propDecidable _) (fun _ ↦ ψ)
      fun _ ↦ @dite _ (AEStronglyMeasurable ψ volume) (Classical.propDecidable _)
        (fun h ↦ h.mk ψ) fun _ ↦ 0 := by rfl

/-- `lpKernelRep ψ` is always strongly measurable. -/
theorem stronglyMeasurable_lpKernelRep (ψ : E → ℝ) : StronglyMeasurable (lpKernelRep ψ) := by
  classical
  rw [lpKernelRep_def]; split_ifs with h1 h2
  exacts [h1, h2.stronglyMeasurable_mk, stronglyMeasurable_const]

/-- Whenever `ψ` is strongly measurable, `lpKernelRep ψ` equals `ψ` everywhere. -/
theorem lpKernelRep_eq_of_stronglyMeasurable {ψ : E → ℝ} (hψ : StronglyMeasurable ψ) :
    lpKernelRep ψ = ψ := by
  classical
  exact dite_eq_left_iff.mpr fun h ↦ absurd hψ h

private lemma measurable_lpDilate_rep (ψ : E → ℝ) (z : E) :
    Measurable fun t : ℝ ↦ lpDilate (lpKernelRep ψ) t z := by
  simp_rw [lpDilate_def]
  exact Measurable.ite measurableSet_Ioi ((measurable_id.pow_const _).mul
    ((stronglyMeasurable_lpKernelRep ψ).measurable.comp
      (measurable_inv.smul measurable_const))) measurable_const

private lemma measurable_lpDilate_cone_rep (ψ : E → ℝ) (z : E) :
    Measurable fun p : E × ℝ ↦ lpDilate (lpKernelRep ψ) p.2 (z + p.1) := by
  simp_rw [lpDilate_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    ((measurable_snd.pow_const _).mul ((stronglyMeasurable_lpKernelRep ψ).measurable.comp
      ((measurable_snd.inv).smul (measurable_const.add measurable_fst)))) measurable_const

private def lpSmulRightKernel {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    (f : E → E → α → ℝ) (x y : E) : ℝ →L[ℝ] Lp ℝ 2 μ :=
  @ite _ (x = y) (Classical.propDecidable _) 0
    (@dite _ (MemLp (f x y) 2 μ) (Classical.propDecidable _)
      (fun h ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (h.toLp _)) fun _ ↦ 0)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma lpSmulRightKernel_diag {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    (f : E → E → α → ℝ) (x : E) : lpSmulRightKernel μ f x x = 0 := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma lpSmulRightKernel_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f : E → E → α → ℝ} {x y : E} (hxy : x ≠ y) (hm : MemLp (f x y) 2 μ) :
    lpSmulRightKernel μ f x y = ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (hm.toLp _) := by
  classical
  simp only [lpSmulRightKernel, hxy, ↓reduceIte, hm, ↓reduceDIte]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lpSmulRightKernel_shift {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    (f : E → E → α → ℝ) (hsh : ∀ x y, f x y = f (x - y) 0) (x y : E) :
    lpSmulRightKernel μ f x y = lpSmulRightKernel μ f (x - y) 0 := by
  classical
  by_cases hxy : x = y
  · rw [lpSmulRightKernel, ite_eq_left_iff.mpr fun h ↦ absurd hxy h, lpSmulRightKernel,
      ite_eq_left_iff.mpr fun h ↦ absurd (sub_eq_zero.mpr hxy) h]
  · simp only [lpSmulRightKernel, ite_eq_right_iff.mpr (fun h ↦ absurd h hxy),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (sub_ne_zero.mpr hxy)), hsh x y]

/-- Hilbert-valued Littlewood–Paley `g`-kernel `K_g(ψ)(x, y) : ℝ →L[ℝ] L²(posMulHaar)`. -/
def lpGKernel (ψ : E → ℝ) (x y : E) : ℝ →L[ℝ] Lp ℝ 2 posMulHaar :=
  lpSmulRightKernel posMulHaar (fun x y t ↦ lpDilate (lpKernelRep ψ) t (x - y)) x y

/-- Definitional unfolding of `MeasureTheory.lpGKernel`. -/
theorem lpGKernel_def (ψ : E → ℝ) (x y : E) : lpGKernel ψ x y =
    @ite _ (x = y) (Classical.propDecidable _) 0
      (@dite _ (MemLp (fun t : ℝ ↦ lpDilate (lpKernelRep ψ) t (x - y)) 2 posMulHaar)
        (Classical.propDecidable _)
        (fun h ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (h.toLp _))
        fun _ ↦ 0) := by rfl

@[simp] theorem lpGKernel_diag (ψ : E → ℝ) (x : E) : lpGKernel ψ x x = 0 :=
  lpSmulRightKernel_diag posMulHaar _ x

private lemma lintegral_posMulHaar_lpDilate_sq_le {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) {u : E} (hu : u ≠ 0) :
    ∫⁻ t, ENNReal.ofReal ((lpDilate ψ t u) ^ 2) ∂posMulHaar ≤
      ENNReal.ofReal (C₁ ^ 2 * (1 / (2 * δ) + 1 / (2 * (finrank ℝ E : ℝ))) *
        ‖u‖ ^ (-2 * (finrank ℝ E : ℝ))) := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu; have hne : Nontrivial E := ⟨⟨u, 0, hu⟩⟩
  have hn_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  set n : ℝ := (finrank ℝ E : ℝ)
  have hlint : ∫⁻ t, ENNReal.ofReal ((lpDilate ψ t u) ^ 2) ∂posMulHaar ≤
      ∫⁻ t, ENNReal.ofReal ((C₁ * t ^ δ / (t + ‖u‖) ^ (n + δ)) ^ 2) ∂posMulHaar := by
    refine lintegral_mono_ae (ae_pos_posMulHaar.mono fun t ht ↦ ENNReal.ofReal_le_ofReal ?_)
    rw [← sq_abs (lpDilate ψ t u)]
    exact sq_le_sq' (by linarith [abs_nonneg (lpDilate ψ t u),
      abs_lpDilate_le_div_add_rpow hψ.abs_le ht u]) (abs_lpDilate_le_div_add_rpow hψ.abs_le ht u)
  refine (hlint.trans (lintegral_posMulHaar_rpow_div_add_rpow_sq_le hψ.delta_pos
    (by linarith) hu0)).trans_eq ?_; congr 1; ring_nf

private lemma memLp_lpDilate_posMulHaar_rep {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) {u : E} (hu : u ≠ 0) :
    MemLp (fun t : ℝ ↦ lpDilate (lpKernelRep ψ) t u) 2 posMulHaar := by
  rw [memLp_iff, eLpNorm_two_real_eq (measurable_lpDilate_rep ψ u).aestronglyMeasurable,
    lpKernelRep_eq_of_stronglyMeasurable hψ.isLittlewoodPaleyKernel.stronglyMeasurable]
  exact (ENNReal.rpow_le_rpow (lintegral_posMulHaar_lpDilate_sq_le hψ hu)
    (by positivity)).trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)

/-- For a Littlewood–Paley kernel `ψ` and any nonzero `u : E`, the dilation scale profile
`t ↦ ψ_t(u)` belongs to `L²(posMulHaar)`. -/
theorem IsLittlewoodPaleyKernel.memLp_lpDilate_posMulHaar {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) {u : E} (hu : u ≠ 0) :
    MemLp (fun t : ℝ ↦ lpDilate ψ t u) 2 posMulHaar := by
  rw [isLittlewoodPaleyKernel_iff] at hψ
  obtain ⟨C₁, C₂, hw⟩ := hψ
  simpa only [lpKernelRep_eq_of_stronglyMeasurable hw.isLittlewoodPaleyKernel.stronglyMeasurable]
    using memLp_lpDilate_posMulHaar_rep hw hu

/-- Off-diagonal evaluation of `lpGKernel ψ`: for `x ≠ y` and `r : ℝ`, `lpGKernel ψ x y r` agrees
`posMulHaar`-almost everywhere with `t ↦ r * lpDilate ψ t (x - y)`. -/
theorem lpGKernel_ae_apply {ψ : E → ℝ} {δ γ : ℝ} (hψ : IsLittlewoodPaleyKernel ψ δ γ)
    {x y : E} (hxy : x ≠ y) (r : ℝ) :
    (lpGKernel ψ x y r : ℝ → ℝ) =ᵐ[posMulHaar] fun t ↦ r * lpDilate ψ t (x - y) := by
  rw [isLittlewoodPaleyKernel_iff] at hψ
  obtain ⟨C₁, C₂, hw⟩ := hψ
  have hm := memLp_lpDilate_posMulHaar_rep hw (sub_ne_zero.mpr hxy)
  have heq : lpGKernel ψ x y =
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (hm.toLp _) :=
    lpSmulRightKernel_eq hxy hm
  rw [heq, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  filter_upwards [Lp.coeFn_smul r (hm.toLp _), hm.coeFn_toLp] with t h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul,
    lpKernelRep_eq_of_stronglyMeasurable hw.isLittlewoodPaleyKernel.stronglyMeasurable]

private lemma lpGKernel_norm_le {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) {x y : E} (hxy : x ≠ y) :
    ‖lpGKernel ψ x y‖ ≤ C₁ * Real.sqrt (1 / (2 * δ) + 1 / (2 * (finrank ℝ E : ℝ))) *
      dist x y ^ (-(finrank ℝ E : ℝ)) := by
  have hm := memLp_lpDilate_posMulHaar_rep hψ (sub_ne_zero.mpr hxy)
  have hne : Nontrivial E := ⟨⟨x, y, hxy⟩⟩
  have hn_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hδ := hψ.delta_pos; have hC₁ := hψ.c1_pos
  rw [lpGKernel, lpSmulRightKernel_eq hxy hm, dist_eq_norm]
  refine norm_smulRight_toLp_le hm hC₁.le (by positivity)
    (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) ?_
  rw [lpKernelRep_eq_of_stronglyMeasurable hψ.isLittlewoodPaleyKernel.stronglyMeasurable]
  exact lintegral_posMulHaar_lpDilate_sq_le hψ (sub_ne_zero.mpr hxy)

private lemma lpGKernel_sub_norm_le {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) {u u' : E} (h2 : 2 * ‖u - u'‖ < ‖u'‖) :
    ‖lpGKernel ψ u 0 - lpGKernel ψ u' 0‖ ≤
      C₂ * Real.sqrt (1 / (2 * δ) + 1 / (2 * ((finrank ℝ E : ℝ) + γ))) *
        (‖u - u'‖ ^ γ * ‖u'‖ ^ (-((finrank ℝ E : ℝ) + γ))) := by
  have hu' : u' ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h2; linarith [norm_nonneg (u - 0)]
  have hu : u ≠ 0 := fun h0 ↦ by
    have : ‖u - u'‖ = ‖u'‖ := by simp [h0]
    linarith [norm_nonneg u']
  have hmu : MemLp (fun t : ℝ ↦ lpDilate (lpKernelRep ψ) t (u - 0)) 2 posMulHaar := by
    simpa only [sub_zero] using memLp_lpDilate_posMulHaar_rep hψ hu
  have hmu' : MemLp (fun t : ℝ ↦ lpDilate (lpKernelRep ψ) t (u' - 0)) 2 posMulHaar := by
    simpa only [sub_zero] using memLp_lpDilate_posMulHaar_rep hψ hu'
  set n : ℝ := (finrank ℝ E : ℝ); have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hδ := hψ.delta_pos; have hγ := hψ.gamma_pos; have hC₂ := hψ.c2_pos
  simp only [lpGKernel]
  rw [lpSmulRightKernel_eq hu hmu, lpSmulRightKernel_eq hu' hmu', smulRight_sub_toLp hmu hmu']
  refine (norm_smulRight_toLp_le (hmu.sub hmu') (K := C₂ * ‖u - u'‖ ^ γ)
    (c := 1 / (2 * δ) + 1 / (2 * (n + γ))) (d := ‖u'‖) (p := n + γ)
    (by positivity) (by positivity) (norm_pos_iff.mpr hu') ?_).trans_eq (by ring)
  simp_rw [Pi.sub_apply, sub_zero,
    lpKernelRep_eq_of_stronglyMeasurable hψ.isLittlewoodPaleyKernel.stronglyMeasurable]
  have hlint : ∫⁻ t, ENNReal.ofReal ((lpDilate ψ t u - lpDilate ψ t u') ^ 2) ∂posMulHaar ≤
      ∫⁻ t, ENNReal.ofReal
        ((C₂ * ‖u - u'‖ ^ γ * t ^ δ / (t + ‖u'‖) ^ (n + δ + γ)) ^ 2) ∂posMulHaar := by
    refine lintegral_mono_ae (ae_pos_posMulHaar.mono fun t ht ↦ ENNReal.ofReal_le_ofReal ?_)
    have habs := abs_lpDilate_sub_le (fun _ _ h2' ↦ hψ.abs_sub_le h2') ht h2.le
    rw [← sq_abs (lpDilate ψ t u - lpDilate ψ t u')]
    exact sq_le_sq' (by linarith [abs_nonneg (lpDilate ψ t u - lpDilate ψ t u')]) habs
  refine (hlint.trans (lintegral_posMulHaar_rpow_div_add_rpow_sq_le
    hδ (by linarith) (norm_pos_iff.mpr hu'))).trans_eq <| congrArg ENNReal.ofReal <| by
      rw [show n + δ + γ - δ = n + γ by ring, show 2 * (δ - (n + δ + γ)) = -2 * (n + γ) by ring]

/-- **Standard CZ theorem for `lpGKernel`**: `lpGKernel ψ` is a standard Calderón–Zygmund kernel
of exponent `γ` valued in `ℝ →L[ℝ] Lp ℝ 2 posMulHaar`. -/
theorem IsLittlewoodPaleyKernel.isStandardCZKernel_lpGKernel {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) :
    ∃ C₀ C : ℝ≥0, IsStandardCZKernel (lpGKernel ψ) C₀ C γ := by
  rw [isLittlewoodPaleyKernel_iff] at hψ
  obtain ⟨C₁, C₂, hw⟩ := hψ
  have hδ := hw.delta_pos; have hγ := hw.gamma_pos; have hC₁ := hw.c1_pos; have hC₂ := hw.c2_pos
  let C₀ : ℝ≥0 := ⟨C₁ * Real.sqrt (1 / (2 * δ) + 1 / (2 * (finrank ℝ E : ℝ))), by positivity⟩
  let Cc : ℝ≥0 := ⟨C₂ * Real.sqrt (1 / (2 * δ) + 1 / (2 * ((finrank ℝ E : ℝ) + γ))),
    by positivity⟩
  refine ⟨C₀, Cc + 2 * C₀ * (2 : ℝ≥0) ^ ((finrank ℝ E : ℝ) + γ),
    isStandardCZKernel_of_sub_zero le_rfl hγ (lpGKernel_diag ψ)
      (lpSmulRightKernel_shift posMulHaar _ fun x y ↦ by simp)
      (fun _ _ hxy ↦ lpGKernel_norm_le hw hxy) (fun _ _ h ↦ lpGKernel_sub_norm_le hw h)⟩

/-- Hilbert-valued Lusin area kernel `K_S(ψ)(x, y) : ℝ →L[ℝ] L²(lusinConeMeasure E)`. -/
def lpSKernel (ψ : E → ℝ) (x y : E) : ℝ →L[ℝ] Lp ℝ 2 (lusinConeMeasure E) :=
  lpSmulRightKernel (lusinConeMeasure E)
    (fun x y p ↦ lpDilate (lpKernelRep ψ) p.2 (x + p.1 - y)) x y

/-- Definitional unfolding of `MeasureTheory.lpSKernel`. -/
theorem lpSKernel_def (ψ : E → ℝ) (x y : E) : lpSKernel ψ x y =
    @ite _ (x = y) (Classical.propDecidable _) 0
      (@dite _ (MemLp (fun p : E × ℝ ↦ lpDilate (lpKernelRep ψ) p.2 (x + p.1 - y)) 2
          (lusinConeMeasure E)) (Classical.propDecidable _)
        (fun h ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (h.toLp _))
        fun _ ↦ 0) := by rfl

@[simp] theorem lpSKernel_diag (ψ : E → ℝ) (x : E) : lpSKernel ψ x x = 0 :=
  lpSmulRightKernel_diag (lusinConeMeasure E) _ x

private lemma integrable_sq_of_lp {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    Integrable (fun y : E ↦ (ψ y) ^ 2) volume := by
  refine (hψ.integrable.norm.const_mul C₁).mono'
    (hψ.isLittlewoodPaleyKernel.stronglyMeasurable.pow 2).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  have hle1 : |ψ y| ≤ C₁ := (hψ.abs_le y).trans (mul_le_of_le_one_right hψ.c1_pos.le
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y])
      (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E), hψ.delta_pos])))
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (ψ y), sq, Real.norm_eq_abs, mul_comm C₁]
  exact mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)

private lemma lintegral_Ioc_ball_rpow_le {A R a : ℝ} (hA : 0 ≤ A)
    (hR : 0 < R) (ha : -1 < a) {F : ℝ → E → ℝ≥0∞}
    (hF : ∀ t ∈ Set.Ioc (0 : ℝ) R, ∀ u ∈ ball (0 : E) t,
      F t u ≤ ENNReal.ofReal (A * t ^ (a + 1))) :
    ∫⁻ t in Set.Ioc (0 : ℝ) R, (∫⁻ u in ball (0 : E) t, F t u ∂volume) *
        ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume ≤
      ENNReal.ofReal (A * (volume (ball (0 : E) 1)).toReal * R ^ (a + 1) / (a + 1)) := by
  set n : ℝ := (finrank ℝ E : ℝ); set V₁ : ℝ := (volume (ball (0 : E) (1 : ℝ))).toReal
  have hV₁_eq : ENNReal.ofReal V₁ = volume (ball (0 : E) (1 : ℝ)) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  have hpt (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) R) :
      (∫⁻ u in ball (0 : E) t, F t u ∂volume) * ENNReal.ofReal (t ^ (-(n + 1))) ≤
      ENNReal.ofReal (A * V₁) * ENNReal.ofReal (t ^ a) := by
    have ht0 : 0 < t := ht.1
    have hint_u : ∫⁻ u in ball (0 : E) t, F t u ∂volume ≤
        ENNReal.ofReal (A * t ^ (a + 1)) * (ENNReal.ofReal (t ^ n) * ENNReal.ofReal V₁) := by
      refine (setLIntegral_mono' measurableSet_ball (hF t ht)).trans_eq ?_
      rw [setLIntegral_const, Measure.addHaar_ball_of_pos volume (0 : E) ht0, hV₁_eq]
      congr 1; simp [n, Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_right hint_u zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; calc A * t ^ (a + 1) * (t ^ n * V₁) * t ^ (-(n + 1))
        = A * V₁ * (t ^ (a + 1) * t ^ n * t ^ (-(n + 1))) := by ring
      _ = A * V₁ * t ^ a := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; ring
  refine (setLIntegral_mono_ae' measurableSet_Ioc (.of_forall hpt)).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_rpow_of_neg_one_lt ha hR,
    ← ENNReal.ofReal_mul (mul_nonneg hA ENNReal.toReal_nonneg)]; congr 1; dsimp [V₁]; ring

private lemma lintegral_Ioi_mul_rpow_le {A R a n : ℝ} (hA : 0 ≤ A) (hR : 0 < R) (ha : a < -1)
    {G : ℝ → ℝ≥0∞} (hG : ∀ t ∈ Set.Ioi R, G t ≤ ENNReal.ofReal (A * t ^ (a + n + 1))) :
    ∫⁻ t in Set.Ioi R, G t * ENNReal.ofReal (t ^ (-(n + 1))) ∂volume ≤
      ENNReal.ofReal (A * R ^ (a + 1) / (-(a + 1))) := by
  have hpt (t : ℝ) (ht : t ∈ Set.Ioi R) :
      G t * ENNReal.ofReal (t ^ (-(n + 1))) ≤ ENNReal.ofReal A * ENNReal.ofReal (t ^ a) := by
    have ht0 : 0 < t := hR.trans ht
    refine (mul_le_mul_of_nonneg_right (hG t ht) zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA]
    congr 1; rw [mul_assoc, ← Real.rpow_add ht0]; congr 2; ring
  refine (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall hpt)).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_rpow_of_lt_neg_one ha hR,
    ← ENNReal.ofReal_mul hA]; congr 1; ring

private lemma lintegral_ball_add_rpow_sq_le [Nontrivial E] {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    ∃ A ≥ 0, ∀ {z : E}, z ≠ 0 →
      ∫⁻ p : E × ℝ, ENNReal.ofReal ((lpDilate ψ p.2 (z + p.1)) ^ 2) ∂(lusinConeMeasure E) ≤
        ENNReal.ofReal (A * ‖z‖ ^ (-2 * (finrank ℝ E : ℝ))) := by
  set n : ℝ := (finrank ℝ E : ℝ); have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hδ := hψ.delta_pos; have hC₁ := hψ.c1_pos
  have hM2_nn : 0 ≤ ∫ y : E, (ψ y) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hM2_eq : ∫⁻ y : E, ENNReal.ofReal ((ψ y) ^ 2) ∂volume =
      ENNReal.ofReal (∫ y : E, (ψ y) ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_sq_of_lp hψ)
      (.of_forall fun _ ↦ sq_nonneg _)).symm
  let A₁ : ℝ := C₁ ^ 2 * (2 : ℝ) ^ (2 * n) * (volume (ball (0 : E) 1)).toReal / (2 * δ)
  let A₂ : ℝ := (∫ y : E, (ψ y) ^ 2) * (2 : ℝ) ^ (2 * n) / (2 * n)
  refine ⟨A₁ + A₂, add_nonneg (by positivity) (by positivity), fun {z} hz ↦ ?_⟩
  set d : ℝ := ‖z‖; have hd : 0 < d := norm_pos_iff.mpr hz
  have hm : Measurable fun p : E × ℝ ↦ ENNReal.ofReal ((lpDilate ψ p.2 (z + p.1)) ^ 2) := by
    rw [← lpKernelRep_eq_of_stronglyMeasurable hψ.isLittlewoodPaleyKernel.stronglyMeasurable]
    exact ((measurable_lpDilate_cone_rep ψ z).pow_const 2).ennreal_ofReal
  rw [lintegral_lusinConeMeasure_eq_prod hm.aemeasurable]; dsimp only
  have hsmall : ∫⁻ t in Set.Ioc 0 (d / 2),
        (∫⁻ u in ball (0 : E) t, ENNReal.ofReal ((lpDilate ψ t (z + u)) ^ 2) ∂volume) *
          ENNReal.ofReal (t ^ (-(n + 1))) ∂volume ≤ ENNReal.ofReal (A₁ * d ^ (-2 * n)) :=
    (lintegral_Ioc_ball_rpow_le (E := E) (A := C₁ ^ 2 * (d / 2) ^ (-2 * (n + δ)))
      (R := d / 2) (a := 2 * δ - 1) (by positivity) (half_pos hd) (by linarith)
      (F := fun t u ↦ ENNReal.ofReal ((lpDilate ψ t (z + u)) ^ 2)) fun t ht u hu ↦ by
        have hzu : d / 2 ≤ ‖z + u‖ := by
          have h1 := norm_le_norm_sub_add z (-u)
          have h2 : ‖u‖ < t := by simpa [mem_ball, dist_zero_right] using hu
          simp only [sub_neg_eq_add, norm_neg] at h1; linarith [ht.2]
        have habs : |lpDilate ψ t (z + u)| ≤ C₁ * t ^ δ / (d / 2) ^ (n + δ) :=
          (abs_lpDilate_le_div_add_rpow hψ.abs_le ht.1 (z + u)).trans
            (div_le_div_of_nonneg_left (mul_nonneg hC₁.le (Real.rpow_nonneg ht.1.le _))
              (by positivity) (Real.rpow_le_rpow (by positivity) (by linarith [ht.1])
                (by linarith)))
        refine ENNReal.ofReal_le_ofReal ((sq_le_div_rpow_sq (half_pos hd) habs).trans_eq ?_)
        rw [mul_pow, rpow_sq_eq (x := t) ht.1.le δ,
          show t ^ (2 * δ) = t ^ (2 * δ - 1 + 1) by congr 1; ring]; ring).trans_eq <|
      congrArg ENNReal.ofReal <| by
        rw [show (2 * δ - 1 + 1 : ℝ) = 2 * δ by ring, show -2 * (n + δ) = -(2 * (n + δ)) by ring,
          div_rpow_neg_eq hd.le zero_le_two, Real.div_rpow hd.le zero_le_two,
          show -(2 * (n + δ)) = -2 * (n + δ) by ring]
        calc C₁ ^ 2 * ((2 : ℝ) ^ (2 * (n + δ)) * d ^ (-2 * (n + δ))) *
              (volume (ball (0 : E) 1)).toReal * (d ^ (2 * δ) / (2 : ℝ) ^ (2 * δ)) / (2 * δ)
            = C₁ ^ 2 * (((2 : ℝ) ^ (2 * (n + δ)) / (2 : ℝ) ^ (2 * δ)) *
                (d ^ (-2 * (n + δ)) * d ^ (2 * δ))) *
                (volume (ball (0 : E) 1)).toReal / (2 * δ) := by ring
          _ = A₁ * d ^ (-2 * n) := by
              rw [← Real.rpow_sub zero_lt_two, ← Real.rpow_add hd,
                show 2 * (n + δ) - 2 * δ = 2 * n by ring,
                show -2 * (n + δ) + 2 * δ = -2 * n by ring]; dsimp [A₁]; ring
  have hlarge : ∫⁻ t in Set.Ioi (d / 2),
        (∫⁻ u in ball (0 : E) t, ENNReal.ofReal ((lpDilate ψ t (z + u)) ^ 2) ∂volume) *
          ENNReal.ofReal (t ^ (-(n + 1))) ∂volume ≤ ENNReal.ofReal (A₂ * d ^ (-2 * n)) :=
    (lintegral_Ioi_mul_rpow_le (A := ∫ y : E, (ψ y) ^ 2) (R := d / 2)
      (a := -2 * n - 1) (n := n) hM2_nn (half_pos hd) (by linarith) fun t ht ↦ by
        have ht0 : 0 < t := (half_pos hd).trans ht
        refine ((setLIntegral_le_lintegral _ _).trans_eq (lintegral_add_left_eq_self
          (fun w : E ↦ ENNReal.ofReal ((lpDilate ψ t w) ^ 2)) z)).trans_eq ?_
        simp_rw [lpDilate_of_pos ψ ht0, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          Measure.lintegral_comp_inv_smul volume (fun y ↦ ENNReal.ofReal ((ψ y) ^ 2)) ht0.ne',
          hM2_eq, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (abs_nonneg _)), mul_comm _ (∫ y, _)]
        congr 2; rw [abs_of_pos (pow_pos ht0 _), ← Real.rpow_natCast t, rpow_sq_eq ht0.le,
          ← Real.rpow_add ht0]; congr 1; ring).trans_eq <| congrArg ENNReal.ofReal <| by
      rw [show -2 * n - 1 + 1 = -(2 * n) by ring, div_rpow_neg_eq hd.le zero_le_two,
        show -(-(2 * n)) = 2 * n by ring, show -(2 * n) = -2 * n by ring]; dsimp [A₂]; ring
  refine (lintegral_Ioi_split_le (half_pos hd) hsmall hlarge).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma memLp_lpDilate_cone [Nontrivial E] {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) {z : E} (hz : z ≠ 0) :
    MemLp (fun p : E × ℝ ↦ lpDilate (lpKernelRep ψ) p.2 (z + p.1)) 2 (lusinConeMeasure E) := by
  obtain ⟨A, _, hA⟩ := lintegral_ball_add_rpow_sq_le hψ
  rw [memLp_iff, eLpNorm_two_real_eq (measurable_lpDilate_cone_rep ψ z).aestronglyMeasurable,
    lpKernelRep_eq_of_stronglyMeasurable hψ.isLittlewoodPaleyKernel.stronglyMeasurable]
  exact (ENNReal.rpow_le_rpow (hA hz) (by positivity)).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)

/-- For a Littlewood–Paley kernel `ψ` and any nonzero `z : E`, the Lusin cone profile
`(u, t) ↦ ψ_t(z + u)` belongs to `L²(lusinConeMeasure E)`. -/
theorem IsLittlewoodPaleyKernel.memLp_lpDilate_lusinCone {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) {z : E} (hz : z ≠ 0) :
    MemLp (fun p : E × ℝ ↦ lpDilate ψ p.2 (z + p.1)) 2 (lusinConeMeasure E) := by
  have : Nontrivial E := ⟨⟨z, 0, hz⟩⟩
  rw [isLittlewoodPaleyKernel_iff] at hψ
  obtain ⟨C₁, C₂, hw⟩ := hψ
  simpa only [lpKernelRep_eq_of_stronglyMeasurable hw.isLittlewoodPaleyKernel.stronglyMeasurable]
    using memLp_lpDilate_cone hw hz

/-- Off-diagonal evaluation of `lpSKernel ψ`: for `x ≠ y` and `r : ℝ`, `lpSKernel ψ x y r` agrees
`lusinConeMeasure E`-almost everywhere with `(u, t) ↦ r * lpDilate ψ t (x + u - y)`. -/
theorem lpSKernel_ae_apply {ψ : E → ℝ} {δ γ : ℝ} (hψ : IsLittlewoodPaleyKernel ψ δ γ)
    {x y : E} (hxy : x ≠ y) (r : ℝ) :
    (lpSKernel ψ x y r : E × ℝ → ℝ) =ᵐ[lusinConeMeasure E]
      fun p ↦ r * lpDilate ψ p.2 (x + p.1 - y) := by
  have : Nontrivial E := ⟨⟨x, y, hxy⟩⟩
  rw [isLittlewoodPaleyKernel_iff] at hψ
  obtain ⟨C₁, C₂, hw⟩ := hψ
  have hm : MemLp (fun p : E × ℝ ↦ lpDilate (lpKernelRep ψ) p.2 (x + p.1 - y)) 2
      (lusinConeMeasure E) := by
    simpa only [show ∀ p : E × ℝ, x + p.1 - y = x - y + p.1 from fun _ ↦ by abel]
      using memLp_lpDilate_cone hw (sub_ne_zero.mpr hxy)
  have heq : lpSKernel ψ x y =
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (hm.toLp _) :=
    lpSmulRightKernel_eq hxy hm
  rw [heq, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  filter_upwards [Lp.coeFn_smul r (hm.toLp _), hm.coeFn_toLp] with p h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul,
    lpKernelRep_eq_of_stronglyMeasurable hw.isLittlewoodPaleyKernel.stronglyMeasurable]

private lemma lpSKernel_norm_le [Nontrivial E] {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    ∃ C₀ : ℝ≥0, ∀ {x y : E}, x ≠ y →
      ‖lpSKernel ψ x y‖ ≤ C₀ * dist x y ^ (-(finrank ℝ E : ℝ)) := by
  obtain ⟨A, hA, hbdA⟩ := lintegral_ball_add_rpow_sq_le hψ
  refine ⟨(⟨Real.sqrt A, Real.sqrt_nonneg _⟩ : ℝ≥0), fun {x y} hxy ↦ ?_⟩
  have hm' : MemLp (fun p : E × ℝ ↦ lpDilate (lpKernelRep ψ) p.2 (x + p.1 - y)) 2
      (lusinConeMeasure E) := by
    simpa only [show ∀ p : E × ℝ, x + p.1 - y = x - y + p.1 from fun _ ↦ by abel]
      using memLp_lpDilate_cone hψ (sub_ne_zero.mpr hxy)
  rw [lpSKernel, lpSmulRightKernel_eq hxy hm', dist_eq_norm]
  refine (norm_smulRight_toLp_le hm' zero_le_one hA (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    ?_).trans_eq (by change 1 * Real.sqrt A * _ = (Real.sqrt A : ℝ) * _; rw [one_mul])
  simp_rw [lpKernelRep_eq_of_stronglyMeasurable hψ.isLittlewoodPaleyKernel.stronglyMeasurable,
    show ∀ p : E × ℝ, x + p.1 - y = (x - y) + p.1 from fun _ ↦ by abel]
  simpa only [one_pow, one_mul] using hbdA (sub_ne_zero.mpr hxy)

private lemma lpDilate_sub_sq_le {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) {t : ℝ} (ht0 : 0 < t)
    (z z' u : E) (h2u : 2 * ‖z - z'‖ ≤ ‖z' + u‖) :
    (lpDilate ψ t (z + u) - lpDilate ψ t (z' + u)) ^ 2 ≤
      C₂ ^ 2 * ‖z - z'‖ ^ (2 * γ) * t ^ (2 * δ) *
        (t + ‖z' + u‖) ^ (-2 * ((finrank ℝ E : ℝ) + δ + γ)) := by
  have habs := abs_lpDilate_sub_le (fun _ _ h2' ↦ hψ.abs_sub_le h2') ht0
    (by rwa [show (z + u) - (z' + u) = z - z' by abel])
  rw [show (z + u) - (z' + u) = z - z' by abel] at habs
  refine (sq_le_div_rpow_sq (by positivity) habs).trans_eq ?_
  rw [mul_pow, mul_pow, rpow_sq_eq (norm_nonneg _) γ, rpow_sq_eq ht0.le δ]

private lemma lpSKernel_sub_regA {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    ∃ A₀ ≥ 0, ∀ {z z' : E}, 4 * ‖z - z'‖ < ‖z'‖ →
      ∫⁻ t in Set.Ioc (0 : ℝ) (‖z'‖ / 4),
        (∫⁻ u in ball (0 : E) t,
          ENNReal.ofReal ((lpDilate ψ t (z + u) - lpDilate ψ t (z' + u)) ^ 2) ∂volume) *
          ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume ≤
        ENNReal.ofReal (A₀ * (‖z - z'‖ ^ (2 * γ) * ‖z'‖ ^ (-2 * ((finrank ℝ E : ℝ) + γ)))) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hδ := hψ.delta_pos; have hγ := hψ.gamma_pos; have hC₂ := hψ.c2_pos
  refine ⟨C₂ ^ 2 * (2 : ℝ) ^ (2 * (n + δ + γ)) * (volume (ball (0 : E) 1)).toReal / (2 * δ),
    by positivity, fun {z z'} h4 ↦ ?_⟩
  set r : ℝ := ‖z - z'‖; set d : ℝ := ‖z'‖
  have hd : 0 < d := lt_of_le_of_lt (by positivity) h4
  have hA := lintegral_Ioc_ball_rpow_le (E := E)
    (A := C₂ ^ 2 * r ^ (2 * γ) * (d / 2) ^ (-2 * (n + δ + γ))) (R := d / 4) (a := 2 * δ - 1)
    (by positivity) (by positivity) (by linarith)
    (F := fun t u ↦ ENNReal.ofReal ((lpDilate ψ t (z + u) - lpDilate ψ t (z' + u)) ^ 2))
    fun t ht u hu ↦ by
      have hzu : d / 2 ≤ ‖z' + u‖ := by
        have h1 := norm_le_norm_sub_add z' (-u)
        have h2 : ‖u‖ < t := by simpa [mem_ball, dist_zero_right] using hu
        simp only [sub_neg_eq_add, norm_neg] at h1; linarith [ht.2]
      refine ENNReal.ofReal_le_ofReal ((lpDilate_sub_sq_le hψ ht.1 z z' u (by linarith)).trans ?_)
      have hden := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [ht.1] :
        d / 2 ≤ t + ‖z' + u‖) (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)] :
          -2 * (n + δ + γ) ≤ 0)
      rw [show (2 * δ - 1 + 1 : ℝ) = 2 * δ by ring]
      calc C₂ ^ 2 * r ^ (2 * γ) * t ^ (2 * δ) * (t + ‖z' + u‖) ^ (-2 * (n + δ + γ))
          ≤ C₂ ^ 2 * r ^ (2 * γ) * t ^ (2 * δ) * (d / 2) ^ (-2 * (n + δ + γ)) := by
            have ht0 : 0 ≤ t ^ (2 * δ) := Real.rpow_nonneg ht.1.le _
            gcongr
        _ = C₂ ^ 2 * r ^ (2 * γ) * (d / 2) ^ (-2 * (n + δ + γ)) * t ^ (2 * δ) := by ring
  refine hA.trans <| ENNReal.ofReal_le_ofReal <| ?_
  rw [show (2 * δ - 1 + 1 : ℝ) = 2 * δ by ring]
  have h4le : (d / 4) ^ (2 * δ) ≤ d ^ (2 * δ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4le (by positivity))
    (by positivity)).trans_eq ?_
  rw [show -2 * (n + δ + γ) = -(2 * (n + δ + γ)) by ring,
    div_rpow_neg_eq hd.le zero_le_two, show -(2 * (n + δ + γ)) = -2 * (n + δ + γ) by ring]
  calc C₂ ^ 2 * r ^ (2 * γ) * ((2 : ℝ) ^ (2 * (n + δ + γ)) * d ^ (-2 * (n + δ + γ))) *
        (volume (ball (0 : E) 1)).toReal * d ^ (2 * δ) / (2 * δ)
      = C₂ ^ 2 * (2 : ℝ) ^ (2 * (n + δ + γ)) * (volume (ball (0 : E) 1)).toReal / (2 * δ) *
          (r ^ (2 * γ) * (d ^ (-2 * (n + δ + γ)) * d ^ (2 * δ))) := by ring
    _ = _ := by rw [← Real.rpow_add hd, show -2 * (n + δ + γ) + 2 * δ = -2 * (n + γ) by ring]

private lemma lpSKernel_sub_regB [Nontrivial E] {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    ∃ B₀ ≥ 0, ∀ {z z' : E}, 4 * ‖z - z'‖ < ‖z'‖ →
      ∫⁻ t in Set.Ioi (‖z'‖ / 4),
        (∫⁻ u in ball (-z') (2 * ‖z - z'‖),
          ENNReal.ofReal ((lpDilate ψ t (z + u) - lpDilate ψ t (z' + u)) ^ 2) ∂volume) *
          ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume ≤
        ENNReal.ofReal
          (B₀ * (‖z - z'‖ ^ (finrank ℝ E : ℝ) * ‖z'‖ ^ (-3 * (finrank ℝ E : ℝ)))) := by
  set n : ℝ := (finrank ℝ E : ℝ); have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hδ := hψ.delta_pos; have hC₁ := hψ.c1_pos
  set V₁ : ℝ := (volume (ball (0 : E) (1 : ℝ))).toReal
  have hV₁_eq : volume (ball (0 : E) (1 : ℝ)) = ENNReal.ofReal V₁ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  refine ⟨4 * C₁ ^ 2 * V₁ * (2 : ℝ) ^ n * (4 : ℝ) ^ (3 * n) / (3 * n), by positivity,
    fun {z z'} h4 ↦ ?_⟩
  set r : ℝ := ‖z - z'‖; set d : ℝ := ‖z'‖
  have hd : 0 < d := lt_of_le_of_lt (by positivity) h4
  refine (lintegral_Ioi_mul_rpow_le (A := 4 * C₁ ^ 2 * V₁ * (2 : ℝ) ^ n * r ^ n)
    (R := d / 4) (a := -3 * n - 1) (n := n) (by positivity) (by positivity) (by linarith)
    fun t ht ↦ ?_).trans_eq (congrArg ENNReal.ofReal <| by
      rw [show -3 * n - 1 + 1 = -(3 * n) by ring, div_rpow_neg_eq hd.le (by norm_num),
        show -(-(3 * n)) = 3 * n by ring, show -(3 * n) = -3 * n by ring]; ring)
  have ht0 : 0 < t := (by positivity : (0 : ℝ) < d / 4).trans ht
  have hu_le (u : E) : (lpDilate ψ t (z + u) - lpDilate ψ t (z' + u)) ^ 2 ≤
      4 * C₁ ^ 2 * t ^ (-2 * n) := by
    have h1 : |lpDilate ψ t (z + u)| ≤ C₁ * t ^ (-n) :=
      abs_lpDilate_le_inv_rpow hC₁.le hδ.le hψ.abs_le ht0 (z + u)
    have h2 : |lpDilate ψ t (z' + u)| ≤ C₁ * t ^ (-n) :=
      abs_lpDilate_le_inv_rpow hC₁.le hδ.le hψ.abs_le ht0 (z' + u)
    have hnn : 0 ≤ 2 * C₁ * t ^ (-n) := by positivity
    rw [← sq_abs (lpDilate ψ t (z + u) - lpDilate ψ t (z' + u))]
    refine (sq_le_sq' (b := 2 * C₁ * t ^ (-n))
      (by linarith [abs_nonneg (lpDilate ψ t (z + u) - lpDilate ψ t (z' + u))])
      ((abs_sub _ _).trans (by linarith))).trans_eq ?_
    rw [mul_pow, mul_pow, rpow_sq_eq ht0.le (-n), show 2 * (-n) = -2 * n by ring]; ring
  refine (setLIntegral_mono' measurableSet_ball
    fun u _ ↦ ENNReal.ofReal_le_ofReal (hu_le u)).trans_eq ?_
  rw [setLIntegral_const]
  rcases eq_or_lt_of_le (show 0 ≤ 2 * r by positivity) with hr0 | hr_pos
  · have hr' : 2 * r = 0 := hr0.symm
    rw [show ball (-z') (2 * r) = ∅ by simp [hr'], measure_empty, mul_zero,
      show r = 0 by linarith, Real.zero_rpow hn_pos.ne']; simp
  · rw [Measure.addHaar_ball_of_pos volume (-z') hr_pos, hV₁_eq,
      ← Real.rpow_natCast (2 * r) (finrank ℝ E), Real.mul_rpow zero_le_two (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [n]
    rw [show -3 * (finrank ℝ E : ℝ) - 1 + (finrank ℝ E : ℝ) + 1 =
      -2 * (finrank ℝ E : ℝ) by ring]; ring

private lemma lpSKernel_sub_regC {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    ∃ C₀ ≥ 0, ∀ {z z' : E}, 4 * ‖z - z'‖ < ‖z'‖ →
      ∫⁻ t in Set.Ioi (‖z'‖ / 4),
        (∫⁻ u in (ball (-z') (2 * ‖z - z'‖))ᶜ,
          ENNReal.ofReal ((lpDilate ψ t (z + u) - lpDilate ψ t (z' + u)) ^ 2) ∂volume) *
          ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume ≤
        ENNReal.ofReal (C₀ * (‖z - z'‖ ^ (2 * γ) * ‖z'‖ ^ (-2 * ((finrank ℝ E : ℝ) + γ)))) := by
  set n : ℝ := (finrank ℝ E : ℝ); have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hδ := hψ.delta_pos; have hγ := hψ.gamma_pos; have hC₂ := hψ.c2_pos
  set I_E : ℝ := ∫ y : E, (1 + ‖y‖) ^ (-2 * (n + δ + γ))
  have hI_E_int : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-2 * (n + δ + γ))) volume := by
    simpa only [neg_mul] using integrable_one_add_norm (E := E) (μ := volume)
      (show n < 2 * (n + δ + γ) by linarith)
  have hI_E_eq : ∫⁻ y : E, ENNReal.ofReal ((1 + ‖y‖) ^ (-2 * (n + δ + γ))) ∂volume =
      ENNReal.ofReal I_E :=
    (ofReal_integral_eq_lintegral_ofReal hI_E_int
      (.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _)).symm
  have hI_E_nn : 0 ≤ I_E := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  refine ⟨C₂ ^ 2 * I_E * (4 : ℝ) ^ (2 * (n + γ)) / (2 * (n + γ)), by positivity,
    fun {z z'} h4 ↦ ?_⟩
  set r : ℝ := ‖z - z'‖; set d : ℝ := ‖z'‖
  have hd : 0 < d := lt_of_le_of_lt (by positivity) h4
  refine (lintegral_Ioi_mul_rpow_le (A := C₂ ^ 2 * I_E * r ^ (2 * γ)) (R := d / 4)
    (a := -2 * (n + γ) - 1) (n := n) (by positivity) (by positivity) (by linarith)
    fun t ht ↦ ?_).trans_eq (congrArg ENNReal.ofReal <| by
      rw [show -2 * (n + γ) - 1 + 1 = -(2 * (n + γ)) by ring, div_rpow_neg_eq hd.le (by norm_num),
        show -(-(2 * (n + γ))) = 2 * (n + γ) by ring, show -(2 * (n + γ)) = -2 * (n + γ) by ring]
      ring)
  have ht0 : 0 < t := (by positivity : (0 : ℝ) < d / 4).trans ht
  have hint_u : ∫⁻ u in (ball (-z') (2 * r))ᶜ,
        ENNReal.ofReal ((lpDilate ψ t (z + u) - lpDilate ψ t (z' + u)) ^ 2) ∂volume ≤
      ENNReal.ofReal (C₂ ^ 2 * r ^ (2 * γ) * t ^ (2 * δ)) *
        ∫⁻ u : E, ENNReal.ofReal ((t + ‖z' + u‖) ^ (-2 * (n + δ + γ))) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_ball.compl fun u hu ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((lpDilate_sub_sq_le hψ ht0 z z' u (by
      simpa [mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm u z'] using hu)).trans_eq (by ring))
  have hscale : ∫⁻ u : E, ENNReal.ofReal ((t + ‖z' + u‖) ^ (-2 * (n + δ + γ))) ∂volume =
      ENNReal.ofReal (t ^ (-n - 2 * δ - 2 * γ)) * ENNReal.ofReal I_E := by
    rw [lintegral_add_left_eq_self
      (fun w : E ↦ ENNReal.ofReal ((t + ‖w‖) ^ (-2 * (n + δ + γ)))) z']
    have hcongr (w : E) : (t + ‖w‖) ^ (-2 * (n + δ + γ)) =
        t ^ (-2 * (n + δ + γ)) * (1 + ‖t⁻¹ • w‖) ^ (-2 * (n + δ + γ)) := by
      rw [show t + ‖w‖ = t * (1 + ‖t⁻¹ • w‖) by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, mul_add, mul_one,
          mul_inv_cancel_left₀ ht0.ne'], Real.mul_rpow ht0.le (by positivity)]
    simp_rw [hcongr, ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Measure.lintegral_comp_inv_smul volume
        (fun y : E ↦ ENNReal.ofReal ((1 + ‖y‖) ^ (-2 * (n + δ + γ)))) ht0.ne',
      hI_E_eq, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
    congr 2; rw [abs_of_pos (pow_pos ht0 _), ← Real.rpow_natCast t, ← Real.rpow_add ht0]
    congr 1; ring
  refine (hint_u.trans_eq (congrArg (ENNReal.ofReal (C₂ ^ 2 * r ^ (2 * γ) * t ^ (2 * δ)) * ·)
    hscale)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1
  rw [show C₂ ^ 2 * r ^ (2 * γ) * t ^ (2 * δ) * (t ^ (-n - 2 * δ - 2 * γ) * I_E) =
      C₂ ^ 2 * I_E * r ^ (2 * γ) * (t ^ (2 * δ) * t ^ (-n - 2 * δ - 2 * γ)) by ring,
    ← Real.rpow_add ht0]; congr 2; ring

private lemma lpSKernel_sub_norm_le_four [Nontrivial E] {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    ∃ Cc : ℝ≥0, ∀ {z z' : E}, 4 * ‖z - z'‖ < ‖z'‖ →
      ‖lpSKernel ψ z 0 - lpSKernel ψ z' 0‖ ≤
        Cc * (‖z - z'‖ ^ min γ (1 / 2) * ‖z'‖ ^ (-((finrank ℝ E : ℝ) + min γ (1 / 2)))) := by
  obtain ⟨A₀, hA_nn, hregA⟩ := lpSKernel_sub_regA hψ
  obtain ⟨B₀, hB_nn, hregB⟩ := lpSKernel_sub_regB hψ
  obtain ⟨C₀, hC_nn, hregC⟩ := lpSKernel_sub_regC hψ
  set M_tot : ℝ := A₀ + B₀ + C₀
  have hM_tot : 0 ≤ M_tot := add_nonneg (add_nonneg hA_nn hB_nn) hC_nn
  refine ⟨(⟨Real.sqrt M_tot, Real.sqrt_nonneg _⟩ : ℝ≥0), fun {z z'} h4 ↦ ?_⟩
  set n : ℝ := (finrank ℝ E : ℝ); have hn_ge1 : 1 ≤ n := Nat.one_le_cast.mpr Module.finrank_pos
  set r : ℝ := ‖z - z'‖; set d : ℝ := ‖z'‖
  have hd : 0 < d := lt_of_le_of_lt (by positivity) h4
  have hz' : z' ≠ 0 := norm_pos_iff.mp hd
  have hz : z ≠ 0 := fun h0 ↦ by
    have : r = d := by simp [r, d, h0]
    linarith [norm_nonneg z']
  have hmz : MemLp (fun p : E × ℝ ↦ lpDilate (lpKernelRep ψ) p.2 (z + p.1 - 0)) 2
      (lusinConeMeasure E) := by simpa only [sub_zero] using memLp_lpDilate_cone hψ hz
  have hmz' : MemLp (fun p : E × ℝ ↦ lpDilate (lpKernelRep ψ) p.2 (z' + p.1 - 0)) 2
      (lusinConeMeasure E) := by simpa only [sub_zero] using memLp_lpDilate_cone hψ hz'
  have hrep := lpKernelRep_eq_of_stronglyMeasurable hψ.isLittlewoodPaleyKernel.stronglyMeasurable
  set γ₀ : ℝ := min γ (1 / 2); have hγ₀_pos : 0 < γ₀ := lt_min hψ.gamma_pos (by norm_num)
  simp only [lpSKernel]
  rw [lpSmulRightKernel_eq hz hmz, lpSmulRightKernel_eq hz' hmz', smulRight_sub_toLp hmz hmz']
  refine (norm_smulRight_toLp_le (hmz.sub hmz') (K := r ^ γ₀) (c := M_tot) (d := d)
    (p := n + γ₀) (Real.rpow_nonneg (norm_nonneg _) _) hM_tot hd ?_).trans_eq
    (by change _ = (Real.sqrt M_tot : ℝ) * _; ring)
  simp_rw [Pi.sub_apply, sub_zero, hrep]
  have hm_diff : Measurable fun p : E × ℝ ↦
      ENNReal.ofReal ((lpDilate ψ p.2 (z + p.1) - lpDilate ψ p.2 (z' + p.1)) ^ 2) := by
    rw [← hrep]; exact (((measurable_lpDilate_cone_rep ψ z).sub
      (measurable_lpDilate_cone_rep ψ z')).pow_const 2).ennreal_ofReal
  rw [lintegral_lusinConeMeasure_eq_prod hm_diff.aemeasurable]; dsimp only
  let F : ℝ → E → ℝ≥0∞ :=
    fun t u ↦ ENNReal.ofReal ((lpDilate ψ t (z + u) - lpDilate ψ t (z' + u)) ^ 2)
  have hF_meas : Measurable (Function.uncurry F) :=
    hm_diff.comp (measurable_snd.prodMk measurable_fst)
  have hmB : Measurable fun t : ℝ ↦
      (∫⁻ u in ball (-z') (2 * r), F t u ∂volume) * ENNReal.ofReal (t ^ (-(n + 1))) :=
    (hF_meas.lintegral_prod_right).mul ((measurable_id.pow_const _).ennreal_ofReal)
  have hBC : ∫⁻ t in Set.Ioi (d / 4),
        (∫⁻ u in ball (0 : E) t, F t u ∂volume) * ENNReal.ofReal (t ^ (-(n + 1))) ∂volume ≤
      (∫⁻ t in Set.Ioi (d / 4),
        (∫⁻ u in ball (-z') (2 * r), F t u ∂volume) * ENNReal.ofReal (t ^ (-(n + 1))) ∂volume) +
      ∫⁻ t in Set.Ioi (d / 4),
        (∫⁻ u in (ball (-z') (2 * r))ᶜ, F t u ∂volume) *
          ENNReal.ofReal (t ^ (-(n + 1))) ∂volume := by
    rw [← lintegral_add_left hmB]
    refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t _ ↦ ?_)
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right ((setLIntegral_le_lintegral _ _).trans_eq
      (lintegral_add_compl (F t) measurableSet_ball).symm) zero_le
  have hr_d : r ≤ d := by linarith [norm_nonneg (z - z')]
  have hr_gamma : r ^ (2 * γ) * d ^ (-2 * (n + γ)) ≤ r ^ (2 * γ₀) * d ^ (-2 * (n + γ₀)) := by
    rw [show (-2 * (n + γ) : ℝ) = -(2 * n + 2 * γ) by ring,
      show (-2 * (n + γ₀) : ℝ) = -(2 * n + 2 * γ₀) by ring]
    exact rpow_mul_neg_rpow_le_of_le (norm_nonneg _) hd hr_d (by gcongr; exact min_le_left _ _)
      (by positivity)
  have hr_n : r ^ n * d ^ (-3 * n) ≤ r ^ (2 * γ₀) * d ^ (-2 * (n + γ₀)) := by
    rw [show (-3 * n : ℝ) = -(2 * n + n) by ring,
      show (-2 * (n + γ₀) : ℝ) = -(2 * n + 2 * γ₀) by ring]
    exact rpow_mul_neg_rpow_le_of_le (norm_nonneg _) hd hr_d
      (by linarith [min_le_right γ (1 / 2)]) (by positivity)
  have hrd_nn : 0 ≤ r ^ (2 * γ₀) * d ^ (-2 * (n + γ₀)) := by positivity
  have h1 := (hregA h4).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr_gamma hA_nn))
  have h2 := (hregB h4).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr_n hB_nn))
  have h3 := (hregC h4).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr_gamma hC_nn))
  refine (lintegral_Ioi_split_le (by positivity : (0 : ℝ) < d / 4) h1
    (hBC.trans (add_le_add h2 h3))).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hB_nn hrd_nn) (mul_nonneg hC_nn hrd_nn),
    ← ENNReal.ofReal_add (mul_nonneg hA_nn hrd_nn)
      (add_nonneg (mul_nonneg hB_nn hrd_nn) (mul_nonneg hC_nn hrd_nn)),
    rpow_sq_eq (norm_nonneg _)]
  congr 1; dsimp [M_tot]; ring

/-- **Standard CZ theorem for `lpSKernel`**: `lpSKernel ψ` is a standard Calderón–Zygmund kernel
of exponent `min γ (1 / 2)` valued in `ℝ →L[ℝ] Lp ℝ 2 (lusinConeMeasure E)`. -/
theorem IsLittlewoodPaleyKernel.isStandardCZKernel_lpSKernel {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) :
    ∃ C₀ C : ℝ≥0, IsStandardCZKernel (lpSKernel ψ) C₀ C (min γ (1 / 2)) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · have hzero : lpSKernel ψ = 0 := by
      funext x y; change lpSKernel ψ x y = 0; rw [Subsingleton.elim x y, lpSKernel_diag]
    rw [hzero]; exact ⟨0, 0, isStandardCZKernel_zero 0 0 (lt_min hψ.gamma_pos (by norm_num))⟩
  rw [isLittlewoodPaleyKernel_iff] at hψ
  obtain ⟨C₁, C₂, hw⟩ := hψ
  obtain ⟨C₀, hC₀⟩ := lpSKernel_norm_le hw
  obtain ⟨Cc, hCc⟩ := lpSKernel_sub_norm_le_four hw
  refine ⟨C₀, Cc + 2 * C₀ * (4 : ℝ≥0) ^ ((finrank ℝ E : ℝ) + min γ (1 / 2)),
    isStandardCZKernel_of_sub_zero (by norm_num : (2 : ℝ≥0) ≤ 4)
      (lt_min hw.gamma_pos (by norm_num)) (lpSKernel_diag ψ)
      (lpSmulRightKernel_shift (lusinConeMeasure E) _ fun x y ↦ by
        ext p; simp [show x + p.1 - y = x - y + p.1 by abel])
      (fun _ _ hxy ↦ hC₀ hxy) (fun _ _ h ↦ hCc h)⟩

end StandardKernels

end MeasureTheory

end
