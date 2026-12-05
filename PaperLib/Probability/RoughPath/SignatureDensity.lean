module

public import PaperLib.Probability.RoughPath.TimeAugmented

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Polish

/-!
# Polishness, Frozen Rough Paths, Time-Augmented Uniqueness, and Signature Density

In Lean with standard axioms, the analytic and measure-theoretic density core for time-augmented
geometric rough paths: (1) rational-polynomial density, `SeparableSpace`, `PolishSpace`, and Borel
measurability on `GeometricPRoughPath` and `TimeAugGeometricPRoughPath`; (2) the jointly continuous
freezing map `freezeRoughPath` with $S(\mathbf{X}^t)_{a, b} = S(\mathbf{X})_{a, t}$ and stopped-path
space `LambdaRoughPath`; (3) the iterated Cauchy time-integral identity and point separation on
`LambdaRoughPath`; and (4) Stone–Weierstrass uniform approximation of continuous path-history
functionals by linear signature functionals on high-probability compact sets.

## Main declarations

- `ProbabilityTheory.instPolishSpaceGeometricPRoughPath`,
  `ProbabilityTheory.instPolishSpaceTimeAugGeometricPRoughPath`: Polishness of geometric and
  time-augmented geometric $p$-rough path spaces.
- `ProbabilityTheory.freezeRoughPath`, `ProbabilityTheory.continuous_freezeRoughPath`,
  `ProbabilityTheory.roughSignature_freezeRoughPath`, `ProbabilityTheory.LambdaRoughPath`,
  `ProbabilityTheory.restrictToLambda`, `ProbabilityTheory.continuous_restrictToLambda`: frozen
  rough paths and the stopped-path space $\Lambda_T$.
- `ProbabilityTheory.integral_pow_mul_tensorPairing_timeAug`,
  `ProbabilityTheory.lambda_eq_of_forall_tensorPairing_eq`,
  `ProbabilityTheory.eq_of_roughSignature_eq_timeAug`: Cauchy iterated time-integral identity and
  signature uniqueness.
- `ProbabilityTheory.exists_compact_tendstoUniformlyOn_signature`: Stone–Weierstrass density of
  linear signature functionals on compact sets of arbitrarily high probability.
-/

public section

open Filter Finset MeasureTheory Real TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma cont_add {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x + g x) :=
  continuous_add.comp (hf.prodMk hg)

private lemma cont_sub {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x - g x) :=
  continuous_sub.comp (hf.prodMk hg)

private lemma cont_mul {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x * g x) :=
  continuous_mul.comp (hf.prodMk hg)

private lemma cont_div_const {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (c : ℝ) : Continuous (fun x ↦ f x / c) :=
  (cont_mul hf (continuous_const (y := c⁻¹))).congr fun x ↦ (div_eq_mul_inv (f x) c).symm

/-! ### Part 1: Rational-polynomial density, `SeparableSpace`, and `PolishSpace` -/

section PolishAndSeparability

private lemma sum_rpow_le_rpow_sum' {m : ℕ} {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) {p : ℝ}
    (hp : 1 ≤ p) : ∑ i : Fin m, (f i) ^ p ≤ (∑ i : Fin m, f i) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set S : ℝ := ∑ i : Fin m, f i; have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hf i
  rcases hS.eq_or_lt with h0 | hpos
  · have hfi : ∀ i : Fin m, f i = 0 := fun i ↦ le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ i)).trans h0.symm.le) (hf i)
    simp only [hfi, Real.zero_rpow hp0.ne', Finset.sum_const_zero]; exact Real.rpow_nonneg hS p
  · have hle : ∀ i : Fin m, (f i / S) ^ p ≤ f i / S := fun i ↦ Real.rpow_le_self_of_le_one
      (div_nonneg (hf i) hpos.le) ((div_le_one hpos).mpr
        (Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ i))) hp
    have hsum : ∑ i : Fin m, (f i / S) ^ p ≤ 1 := (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq
      (by rw [← Finset.sum_div]; exact div_self hpos.ne')
    calc ∑ i : Fin m, (f i) ^ p = S ^ p * ∑ i : Fin m, (f i / S) ^ p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.div_rpow (hf i) hpos.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpos p).ne']
      _ ≤ S ^ p * 1 := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hpos.le p)
      _ = S ^ p := mul_one _

private lemma fin_sum_sub_telescope' : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ),
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0
  | 0, _ => by simp
  | m + 1, f => by
      rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
      rw [fin_sum_sub_telescope' (fun i : Fin (m + 1) ↦ f i.castSucc)]; simp

private lemma abs_smoothSignatureLevel_sub_le {d : ℕ} {x y : ℝ → Fin d → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) {a b M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hbx : ∀ r ∈ Set.Icc a b, ‖deriv x r‖ ≤ M) (hby : ∀ r ∈ Set.Icc a b, ‖deriv y r‖ ≤ M)
    (hdiff : ∀ r ∈ Set.Icc a b, ‖deriv x r - deriv y r‖ ≤ δ) :
    ∀ (k : ℕ) {s t : ℝ} (_hs : a ≤ s) (_hst : s ≤ t) (_ht : t ≤ b) (w : Fin k → Fin d),
      |smoothSignatureLevel x k s t w - smoothSignatureLevel y k s t w| ≤
        (k : ℝ) * M ^ (k - 1) * δ * (t - s) ^ k
  | 0, _, _, _, _, _, _ => by simp [smoothSignatureLevel_zero]
  | k + 1, s, t, hs, hst, ht, w => by
    rw [smoothSignatureLevel_succ, smoothSignatureLevel_succ]
    have hintx : IntervalIntegrable (fun u ↦ smoothSignatureLevel x k s u (fun i ↦ w i.castSucc) *
        deriv x u (w (Fin.last k))) volume s t :=
      (cont_mul (continuous_smoothSignatureLevel hx k s _)
        ((continuous_apply _).comp (hx.continuous_deriv le_rfl))).intervalIntegrable s t
    have hinty : IntervalIntegrable (fun u ↦ smoothSignatureLevel y k s u (fun i ↦ w i.castSucc) *
        deriv y u (w (Fin.last k))) volume s t :=
      (cont_mul (continuous_smoothSignatureLevel hy k s _)
        ((continuous_apply _).comp (hy.continuous_deriv le_rfl))).intervalIntegrable s t
    rw [← intervalIntegral.integral_sub hintx hinty]
    have hbd_int : ∀ u ∈ Set.uIoc s t,
        ‖smoothSignatureLevel x k s u (fun i ↦ w i.castSucc) * deriv x u (w (Fin.last k)) -
          smoothSignatureLevel y k s u (fun i ↦ w i.castSucc) * deriv y u (w (Fin.last k))‖ ≤
          ((k + 1 : ℕ) : ℝ) * M ^ k * δ * (t - s) ^ k := by
      intro u hu; rw [Set.uIoc_of_le hst] at hu
      have hu_mem : u ∈ Set.Icc a b := ⟨hs.trans hu.1.le, hu.2.trans ht⟩
      have hus : u - s ≤ t - s := by linarith [hu.2]
      have hsplit : smoothSignatureLevel x k s u (fun i ↦ w i.castSucc) *
            deriv x u (w (Fin.last k)) -
          smoothSignatureLevel y k s u (fun i ↦ w i.castSucc) * deriv y u (w (Fin.last k)) =
          (smoothSignatureLevel x k s u (fun i ↦ w i.castSucc) -
              smoothSignatureLevel y k s u (fun i ↦ w i.castSucc)) * deriv y u (w (Fin.last k)) +
            smoothSignatureLevel x k s u (fun i ↦ w i.castSucc) *
              (deriv x u (w (Fin.last k)) - deriv y u (w (Fin.last k))) := by ring
      rw [hsplit, Real.norm_eq_abs]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have h1 := (abs_smoothSignatureLevel_sub_le hx hy hM hδ hbx hby hdiff k hs hu.1.le
        (hu.2.trans ht) (fun i ↦ w i.castSucc)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hu.1.le) hus k) (by positivity))
      have h2 := (norm_le_pi_norm (deriv y u) (w (Fin.last k))).trans (hby u hu_mem)
      have h3 := ((norm_le_pi_norm (smoothSignatureLevel x k s u) (fun i ↦ w i.castSucc)).trans
        (norm_smoothSignature_le_of_deriv_le hx hM hbx k hs hu.1.le (hu.2.trans ht))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hu.1.le) hus k)
          (pow_nonneg hM k))
      have h4 := (norm_le_pi_norm (deriv x u - deriv y u) (w (Fin.last k))).trans (hdiff u hu_mem)
      have ht1 : |smoothSignatureLevel x k s u (fun i ↦ w i.castSucc) -
            smoothSignatureLevel y k s u (fun i ↦ w i.castSucc)| * |deriv y u (w (Fin.last k))| ≤
          (k : ℝ) * M ^ k * δ * (t - s) ^ k := by
        cases k with
        | zero => simp [smoothSignatureLevel_zero]
        | succ k0 =>
          exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq
            (by simp only [Nat.add_sub_cancel, pow_succ]; ring)
      have ht2 := (mul_le_mul h3 h4 (abs_nonneg _) (by positivity)).trans_eq
        (show M ^ k * (t - s) ^ k * δ = M ^ k * δ * (t - s) ^ k by ring)
      exact (add_le_add ht1 ht2).trans_eq (by push_cast; ring)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at hint
    exact hint.trans_eq (by simp only [Nat.add_sub_cancel, pow_succ]; ring)

private lemma dist_smoothPRoughPath_le_of_deriv_sub_le {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    {x y : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hbx : ∀ r ∈ Set.Icc a b, ‖deriv x r‖ ≤ M) (hby : ∀ r ∈ Set.Icc a b, ‖deriv y r‖ ≤ M)
    (hdiff : ∀ r ∈ Set.Icc a b, ‖deriv x r - deriv y r‖ ≤ δ) :
    dist (smoothPRoughPath hp a b x hx) (smoothPRoughPath hp a b y hy) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
        (k.1 : ℝ) * M ^ (k.1 - 1) * δ * (max (b - a) 0) ^ k.1 := by
  rw [dist_pRoughPath_eq, ePVarDist_def]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
      (k.1 : ℝ) * M ^ (k.1 - 1) * δ * (max (b - a) 0) ^ k.1 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ENNReal.toReal_le_of_le_ofReal hsum_nn ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
  have hk_pos : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 0 < p / (k.1 : ℝ) := div_pos (zero_lt_one.trans_le hp) hk_pos
  set Ck : ℝ := (k.1 : ℝ) * M ^ (k.1 - 1) * δ
  have hCk : 0 ≤ Ck := by positivity
  rw [ePVar_def, ENNReal.rpow_inv_le_iff hq]
  refine iSup_le fun m ↦ iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  have hterm : ∀ i : Fin m,
      (‖(smoothPRoughPath hp a b x hx).toFun (t i.castSucc) (t i.succ) k -
        (smoothPRoughPath hp a b y hy).toFun (t i.castSucc) (t i.succ) k‖ₑ) ^ (p / (k.1 : ℝ)) ≤
        ENNReal.ofReal ((Ck * ((t i.succ).1 - (t i.castSucc).1) ^ k.1) ^ (p / (k.1 : ℝ))) :=
      fun i ↦ by
    have hti : (t i.castSucc).1 ≤ (t i.succ).1 := ht (Fin.castSucc_le_succ i)
    have hnorm : ‖(smoothPRoughPath hp a b x hx).toFun (t i.castSucc) (t i.succ) k -
        (smoothPRoughPath hp a b y hy).toFun (t i.castSucc) (t i.succ) k‖ ≤
        Ck * ((t i.succ).1 - (t i.castSucc).1) ^ k.1 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ by
        rw [Real.norm_eq_abs]
        exact abs_smoothSignatureLevel_sub_le hx hy hM hδ hbx hby hdiff k.1
          (t i.castSucc).2.1 hti (t i.succ).2.2 w
    rw [← ofReal_norm]
    have hdt0 : 0 ≤ (t i.succ).1 - (t i.castSucc).1 := sub_nonneg.mpr hti
    calc (ENNReal.ofReal ‖(smoothPRoughPath hp a b x hx).toFun (t i.castSucc) (t i.succ) k -
          (smoothPRoughPath hp a b y hy).toFun (t i.castSucc) (t i.succ) k‖) ^ (p / (k.1 : ℝ))
        ≤ (ENNReal.ofReal (Ck * ((t i.succ).1 - (t i.castSucc).1) ^ k.1)) ^ (p / (k.1 : ℝ)) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hnorm) hq.le
      _ = ENNReal.ofReal ((Ck * ((t i.succ).1 - (t i.castSucc).1) ^ k.1) ^ (p / (k.1 : ℝ))) :=
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCk (pow_nonneg hdt0 k.1)) hq.le
  have hp_pow : ∀ i : Fin m,
      (Ck * ((t i.succ).1 - (t i.castSucc).1) ^ k.1) ^ (p / (k.1 : ℝ)) =
      Ck ^ (p / (k.1 : ℝ)) * ((t i.succ).1 - (t i.castSucc).1) ^ p := fun i ↦ by
    have hdt : 0 ≤ (t i.succ).1 - (t i.castSucc).1 := sub_nonneg.mpr (ht (Fin.castSucc_le_succ i))
    rw [Real.mul_rpow hCk (pow_nonneg hdt _), ← Real.rpow_natCast _ k.1, ← Real.rpow_mul hdt,
      mul_div_cancel₀ p hk_pos.ne']
  calc ∑ i : Fin m, (‖(smoothPRoughPath hp a b x hx).toFun (t i.castSucc) (t i.succ) k -
          (smoothPRoughPath hp a b y hy).toFun (t i.castSucc) (t i.succ) k‖ₑ) ^ (p / (k.1 : ℝ))
      ≤ ∑ i : Fin m, ENNReal.ofReal (Ck ^ (p / (k.1 : ℝ)) *
          ((t i.succ).1 - (t i.castSucc).1) ^ p) := Finset.sum_le_sum fun i _ ↦
            (hterm i).trans_eq (by rw [hp_pow i])
    _ = ENNReal.ofReal (∑ i : Fin m, Ck ^ (p / (k.1 : ℝ)) *
          ((t i.succ).1 - (t i.castSucc).1) ^ p) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg hCk _)
          (Real.rpow_nonneg (sub_nonneg.mpr (ht (Fin.castSucc_le_succ i))) _)).symm
    _ = ENNReal.ofReal (Ck ^ (p / (k.1 : ℝ)) *
          ∑ i : Fin m, ((t i.succ).1 - (t i.castSucc).1) ^ p) := by rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (Ck ^ (p / (k.1 : ℝ)) * (max (b - a) 0) ^ p) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hCk _))
        refine (sum_rpow_le_rpow_sum'
          (fun i ↦ sub_nonneg.mpr (ht (Fin.castSucc_le_succ i))) hp).trans ?_
        rw [fin_sum_sub_telescope' (fun i ↦ (t i).1)]
        rcases le_or_gt a b with hab | hba
        · exact Real.rpow_le_rpow (sub_nonneg.mpr (ht (Fin.zero_le (Fin.last m))))
            (by linarith [(t (Fin.last m)).2.2, (t 0).2.1, le_max_left (b - a) 0])
            (zero_le_one.trans hp)
        · exact absurd ((t 0).2.1.trans (t 0).2.2) (not_le.mpr hba)
    _ = (ENNReal.ofReal (Ck * (max (b - a) 0) ^ k.1)) ^ (p / (k.1 : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
          Real.mul_rpow hCk (pow_nonneg (le_max_right _ _) _),
          ← Real.rpow_natCast (max (b - a) 0) k.1, ← Real.rpow_mul (le_max_right _ _),
          mul_div_cancel₀ p hk_pos.ne']

/-- Smooth $C^1$ path defined by a rational polynomial `q : Σ m : ℕ, Fin d → Fin (m + 1) → ℚ`. -/
def ratPolyPath (d : ℕ) (q : Σ m : ℕ, Fin d → Fin (m + 1) → ℚ) (t : ℝ) (i : Fin d) : ℝ :=
  ∑ j : Fin (q.1 + 1), (q.2 i j : ℝ) * t ^ j.1

theorem contDiff_ratPolyPath (d : ℕ) (q : Σ m : ℕ, Fin d → Fin (m + 1) → ℚ) :
    ContDiff ℝ 1 (ratPolyPath d q) := by
  rw [contDiff_pi]
  intro i
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_id.pow j.1)

private lemma exists_ratPolyPath_deriv_near {d : ℕ} {a b δ : ℝ} (hδ : 0 < δ)
    {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) :
    ∃ q : Σ m : ℕ, Fin d → Fin (m + 1) → ℚ,
      ∀ r ∈ Set.Icc a b, ‖deriv (ratPolyPath d q) r - deriv x r‖ ≤ δ := by
  have hpoly_i : ∀ i : Fin d, ∃ P : Polynomial ℝ, ∀ r ∈ Set.Icc a b,
      |P.eval r - deriv x r i| < δ / 2 := fun i ↦
    exists_polynomial_near_of_continuousOn a b (fun r ↦ deriv x r i)
      ((continuous_apply i).comp (hx.continuous_deriv le_rfl)).continuousOn (δ / 2) (half_pos hδ)
  choose P hP using hpoly_i
  let Ndeg : ℕ := Finset.univ.sup (fun i : Fin d ↦ (P i).natDegree)
  let R_ab : ℝ := max (|a|) (|b|) + 1
  have hR_ab : ∀ r ∈ Set.Icc a b, |r| ≤ R_ab := fun r hr ↦ by
    have h1 : -max (|a|) (|b|) ≤ r := by
      linarith [neg_abs_le a, neg_le_neg (le_max_left (|a|) (|b|)), hr.1]
    have h2 : r ≤ max (|a|) (|b|) := by linarith [le_abs_self b, le_max_right (|a|) (|b|), hr.2]
    linarith [abs_le.mpr ⟨h1, h2⟩]
  let powSum : ℝ := ∑ j : Fin (Ndeg + 1), R_ab ^ j.1 + 1
  have hpowSum : 0 < powSum := by
    have : 0 ≤ ∑ j : Fin (Ndeg + 1), R_ab ^ j.1 :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by positivity) _
    linarith
  have hrat_coeff : ∀ (i : Fin d) (j : Fin (Ndeg + 1)), ∃ qij : ℚ,
      |(qij : ℝ) - (P i).coeff j.1| < δ / (2 * powSum) := fun i j ↦ by
    obtain ⟨qij, hq1, hq2⟩ := exists_rat_btwn (show (P i).coeff j.1 - δ / (2 * powSum) <
      (P i).coeff j.1 + δ / (2 * powSum) by linarith [div_pos hδ (by positivity : 0 < 2 * powSum)])
    exact ⟨qij, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose qij hqij using hrat_coeff
  let c : Fin d → Fin (Ndeg + 2) → ℚ := fun i m ↦
    if hm : m.1 = 0 then 0 else qij i ⟨m.1 - 1, by omega⟩ / (m.1 : ℚ)
  let q : Σ m : ℕ, Fin d → Fin (m + 1) → ℚ := ⟨Ndeg + 1, c⟩
  have hderiv_q : ∀ r (i : Fin d), deriv (ratPolyPath d q) r i =
      ∑ j : Fin (Ndeg + 1), (qij i j : ℝ) * r ^ j.1 := fun r i ↦ by
    have hd := (hasDerivAt_coord_of_contDiff (contDiff_ratPolyPath d q) i r).deriv
    rw [← hd]
    have hd_sum : HasDerivAt (fun t ↦ ratPolyPath d q t i)
        (∑ j : Fin (Ndeg + 1), (qij i j : ℝ) * r ^ j.1) r := by
      have hsum_eq : (fun t ↦ ratPolyPath d q t i) =
          fun t ↦ ∑ m : Fin (Ndeg + 2), (c i m : ℝ) * t ^ m.1 := rfl
      rw [hsum_eq]
      have hterm_d (m : Fin (Ndeg + 2)) :
          HasDerivAt (fun t ↦ (c i m : ℝ) * t ^ m.1)
            ((c i m : ℝ) * ((m.1 : ℝ) * r ^ (m.1 - 1))) r :=
        (hasDerivAt_pow m.1 r).const_mul (c i m : ℝ)
      have hd_m := HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ hterm_d m
      have hderiv_eq : (∑ m : Fin (Ndeg + 2), (c i m : ℝ) * ((m.1 : ℝ) * r ^ (m.1 - 1))) =
          ∑ j : Fin (Ndeg + 1), (qij i j : ℝ) * r ^ j.1 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.cast_zero, mul_zero, c, ↓reduceDIte, Rat.cast_zero,
          zero_mul, zero_add, Fin.val_succ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hne : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
        simp only [hne, ↓reduceDIte, Nat.add_sub_cancel, Rat.cast_div]
        push_cast
        field_simp
      exact hderiv_eq ▸ hd_m
    exact hd_sum.deriv
  refine ⟨q, fun r hr ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg hδ.le]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, hderiv_q r i]
  have hPeval : (P i).eval r = ∑ j : Fin (Ndeg + 1), (P i).coeff j.1 * r ^ j.1 := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (Finset.le_sup (f := fun j ↦ (P j).natDegree)
      (Finset.mem_univ i)) (Nat.lt_succ_self Ndeg)), ← Fin.sum_univ_eq_sum_range]
  have h1 : |∑ j : Fin (Ndeg + 1), (qij i j : ℝ) * r ^ j.1 - (P i).eval r| < δ / 2 := by
    rw [hPeval, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    have hterm : ∀ j : Fin (Ndeg + 1),
        |(qij i j : ℝ) * r ^ j.1 - (P i).coeff j.1 * r ^ j.1| ≤
          (δ / (2 * powSum)) * R_ab ^ j.1 := fun j ↦ by
      rw [← sub_mul, abs_mul, abs_pow]
      exact mul_le_mul (hqij i j).le (pow_le_pow_left₀ (abs_nonneg r) (hR_ab r hr) j.1)
        (pow_nonneg (abs_nonneg r) _) (by positivity)
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_lt ?_
    rw [← Finset.mul_sum]
    calc (δ / (2 * powSum)) * ∑ j : Fin (Ndeg + 1), R_ab ^ j.1
        < (δ / (2 * powSum)) * powSum := by
          gcongr; change ∑ j : Fin (Ndeg + 1), R_ab ^ j.1 < _ + 1; linarith
      _ = δ / 2 := by field_simp [hpowSum.ne']
  linarith [abs_sub_le (∑ j : Fin (Ndeg + 1), (qij i j : ℝ) * r ^ j.1) ((P i).eval r) (deriv x r i),
    hP i r hr]

private lemma exists_deriv_tol_smoothPRoughPath {d : ℕ} {p a b η : ℝ} (hp : 1 ≤ p) (hη : 0 < η)
    {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) :
    ∃ δ > 0, ∀ {y : ℝ → Fin d → ℝ} (hy : ContDiff ℝ 1 y),
      (∀ r ∈ Set.Icc a b, ‖deriv y r - deriv x r‖ ≤ δ) →
      dist (smoothPRoughPath hp a b y hy) (smoothPRoughPath hp a b x hx) < η := by
  by_cases hab : a ≤ b
  · obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hx.continuous_deriv le_rfl).continuousOn (s := Set.Icc a b)
    set M : ℝ := max M0 0 + 1; have hM : 0 < M := by positivity
    have hbx : ∀ r ∈ Set.Icc a b, ‖deriv x r‖ ≤ M := fun r hr ↦
      (hM0 r hr).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
    let D : ℝ := max (b - a) 0
    let factor : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
      (k.1 : ℝ) * M ^ (k.1 - 1) * D ^ k.1 + 1
    have hfactor : 0 < factor := by
      have : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
          (k.1 : ℝ) * M ^ (k.1 - 1) * D ^ k.1 := Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    set δ : ℝ := min 1 (η / factor)
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hη hfactor)
    refine ⟨δ, hδ, fun {y} hy hdiff ↦ ?_⟩
    have hby : ∀ r ∈ Set.Icc a b, ‖deriv y r‖ ≤ M := fun r hr ↦ by
      linarith [norm_le_norm_sub_add (deriv y r) (deriv x r),
        (hM0 r hr).trans (le_max_left M0 0), hdiff r hr, show δ ≤ 1 from min_le_left _ _]
    refine (dist_smoothPRoughPath_le_of_deriv_sub_le hp hy hx hM.le hδ.le hby hbx hdiff).trans_lt ?_
    have hmul_eq : ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
        (k.1 : ℝ) * M ^ (k.1 - 1) * δ * D ^ k.1 = (factor - 1) * δ := by
      simp only [factor, add_sub_cancel_right, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show max (b - a) 0 = D from rfl, hmul_eq]
    calc (factor - 1) * δ < factor * δ := mul_lt_mul_of_pos_right (by linarith) hδ
      _ ≤ factor * (η / factor) := mul_le_mul_of_nonneg_left (min_le_right _ _) hfactor.le
      _ = η := mul_div_cancel₀ _ hfactor.ne'
  · refine ⟨1, zero_lt_one, fun {y} hy _ ↦ ?_⟩
    have h0 : dist (smoothPRoughPath hp a b y hy) (smoothPRoughPath hp a b x hx) = 0 := by
      rw [dist_eq_zero]; ext s; exact absurd (s.2.1.trans s.2.2) hab
    rwa [h0]

/-- Rational polynomial paths are dense in `GeometricPRoughPath d hp a b`. -/
theorem denseRange_smoothGeometricPRoughPath_ratPoly (d : ℕ) {p a b : ℝ} (hp : 1 ≤ p) :
    DenseRange (fun q : Σ m : ℕ, Fin d → Fin (m + 1) → ℚ ↦
      smoothGeometricPRoughPath hp a b (ratPolyPath d q) (contDiff_ratPolyPath d q)) := by
  rw [Metric.denseRange_iff]; intro X ε hε
  obtain ⟨Z, hZ_mem, hZ_tend⟩ := mem_closure_iff_seq_limit.mp X.2
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hZ_tend (ε / 2) (half_pos hε)
  obtain ⟨x, hx, hZ_eq⟩ := hZ_mem N₀
  have hdist_xX : dist (smoothGeometricPRoughPath hp a b x hx) X < ε / 2 := by
    change dist (smoothPRoughPath hp a b x hx) X.1 < ε / 2; rw [hZ_eq.symm]; exact hN₀ N₀ le_rfl
  obtain ⟨δ, hδ, htol⟩ := exists_deriv_tol_smoothPRoughPath hp (half_pos hε) hx
  obtain ⟨q, hdiff_q⟩ := exists_ratPolyPath_deriv_near hδ hx
  refine ⟨q, ?_⟩; rw [dist_comm]
  exact (dist_triangle _ (smoothGeometricPRoughPath hp a b x hx) _).trans_lt
    ((add_lt_add (htol (contDiff_ratPolyPath d q) hdiff_q) hdist_xX).trans_eq (add_halves ε))

noncomputable instance instSeparableSpaceGeometricPRoughPath (d : ℕ) {p a b : ℝ} (hp : 1 ≤ p) :
    SeparableSpace (GeometricPRoughPath d hp a b) :=
  (denseRange_smoothGeometricPRoughPath_ratPoly d hp).separableSpace'

noncomputable instance instSecondCountableGeometricPRoughPath (d : ℕ) {p a b : ℝ} (hp : 1 ≤ p) :
    SecondCountableTopology (GeometricPRoughPath d hp a b) :=
  UniformSpace.secondCountable_of_separable _

noncomputable instance instPolishSpaceGeometricPRoughPath (d : ℕ) {p a b : ℝ} (hp : 1 ≤ p) :
    PolishSpace (GeometricPRoughPath d hp a b) :=
  inferInstance

/-- Time-augmented rational polynomial paths are dense in `TimeAugGeometricPRoughPath d hp a b`. -/
theorem denseRange_timeAugSmoothGeometricPRoughPath_ratPoly (d : ℕ) {p a b : ℝ} (hp : 1 ≤ p) :
    DenseRange (fun q : Σ m : ℕ, Fin d → Fin (m + 1) → ℚ ↦
      timeAugSmoothGeometricPRoughPath hp a b (ratPolyPath d q) (contDiff_ratPolyPath d q)) := by
  rw [Metric.denseRange_iff]; intro X ε hε
  obtain ⟨Z, hZ_mem, hZ_tend⟩ := mem_closure_iff_seq_limit.mp X.2
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hZ_tend (ε / 2) (half_pos hε)
  obtain ⟨x, hx, hZ_eq⟩ := hZ_mem N₀
  have hdist_xX : dist (timeAugSmoothGeometricPRoughPath hp a b x hx) X < ε / 2 := by
    change dist (smoothPRoughPath hp a b (timeAugPath x) (contDiff_timeAugPath hx)) X.1 < ε / 2
    rw [hZ_eq.symm]; exact hN₀ N₀ le_rfl
  obtain ⟨δ, hδ, htol⟩ := exists_deriv_tol_smoothPRoughPath hp (half_pos hε)
    (contDiff_timeAugPath hx)
  obtain ⟨q, hdiff_q_base⟩ := exists_ratPolyPath_deriv_near hδ hx
  have hderiv_ta : ∀ (y : ℝ → Fin d → ℝ) (hy : ContDiff ℝ 1 y) r (j : Fin (1 + d)),
      deriv (timeAugPath y) r j =
        if hj : j.1 = 0 then 1 else deriv y r ⟨j.1 - 1, by omega⟩ := fun y hy r j ↦ by
    rw [← (hasDerivAt_coord_of_contDiff (contDiff_timeAugPath hy) j r).deriv]
    by_cases hj : j.1 = 0
    · obtain rfl : j = 0 := Fin.ext hj; simp_rw [timeAugPath_zero]; simp
    · simp only [hj, ↓reduceDIte]
      let i : Fin d := ⟨j.1 - 1, by omega⟩
      have hfun : (fun r ↦ timeAugPath y r j) = fun r ↦ y r i := funext fun r ↦ by
        rw [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext (by dsimp [i]; omega), timeAugPath_succ]
      rw [hfun]; exact (hasDerivAt_coord_of_contDiff hy i r).deriv
  have hdiff_q : ∀ r ∈ Set.Icc a b,
      ‖deriv (timeAugPath (ratPolyPath d q)) r - deriv (timeAugPath x) r‖ ≤ δ := fun r hr ↦ by
    refine (pi_norm_le_iff_of_nonneg hδ.le).mpr fun j ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, hderiv_ta _ (contDiff_ratPolyPath d q) r j,
      hderiv_ta x hx r j]
    by_cases hj : j.1 = 0
    · simp [hj, hδ.le]
    · simp only [hj, ↓reduceDIte]
      exact (norm_le_pi_norm _ ⟨j.1 - 1, by omega⟩).trans (hdiff_q_base r hr)
  refine ⟨q, ?_⟩; rw [dist_comm]
  exact (dist_triangle _ (timeAugSmoothGeometricPRoughPath hp a b x hx) _).trans_lt
    ((add_lt_add (htol (contDiff_timeAugPath (contDiff_ratPolyPath d q)) hdiff_q)
      hdist_xX).trans_eq (add_halves ε))

noncomputable instance instSeparableSpaceTimeAugGeometricPRoughPath (d : ℕ) {p a b : ℝ}
    (hp : 1 ≤ p) : SeparableSpace (TimeAugGeometricPRoughPath d hp a b) :=
  (denseRange_timeAugSmoothGeometricPRoughPath_ratPoly d hp).separableSpace'

noncomputable instance instSecondCountableTimeAugGeometricPRoughPath (d : ℕ) {p a b : ℝ}
    (hp : 1 ≤ p) : SecondCountableTopology (TimeAugGeometricPRoughPath d hp a b) :=
  UniformSpace.secondCountable_of_separable _

noncomputable instance instPolishSpaceTimeAugGeometricPRoughPath (d : ℕ) {p a b : ℝ}
    (hp : 1 ≤ p) : PolishSpace (TimeAugGeometricPRoughPath d hp a b) := inferInstance

end PolishAndSeparability

/-- Canonical Borel measurable space on `GeometricPRoughPath d hp a b`. -/
noncomputable instance instMeasurableSpaceGeometricPRoughPath (d : ℕ) {p a b : ℝ} (hp : 1 ≤ p) :
    MeasurableSpace (GeometricPRoughPath d hp a b) := borel (GeometricPRoughPath d hp a b)

/-- `GeometricPRoughPath d hp a b` carries the Borel $\sigma$-algebra of its metric. -/
instance instBorelSpaceGeometricPRoughPath (d : ℕ) {p a b : ℝ} (hp : 1 ≤ p) :
    BorelSpace (GeometricPRoughPath d hp a b) := ⟨rfl⟩

/-- Canonical Borel measurable space on `TimeAugGeometricPRoughPath d hp a b`. -/
noncomputable instance instMeasurableSpaceTimeAugGeometricPRoughPath (d : ℕ) {p a b : ℝ}
    (hp : 1 ≤ p) : MeasurableSpace (TimeAugGeometricPRoughPath d hp a b) :=
  borel (TimeAugGeometricPRoughPath d hp a b)

/-- `TimeAugGeometricPRoughPath d hp a b` carries the Borel $\sigma$-algebra of its metric. -/
instance instBorelSpaceTimeAugGeometricPRoughPath (d : ℕ) {p a b : ℝ} (hp : 1 ≤ p) :
    BorelSpace (TimeAugGeometricPRoughPath d hp a b) := ⟨rfl⟩

@[simp, grind =]
theorem ratPolyPath_apply (d : ℕ) (q : Σ m : ℕ, Fin d → Fin (m + 1) → ℚ) (t : ℝ) (i : Fin d) :
    ratPolyPath d q t i = ∑ j : Fin (q.1 + 1), (q.2 i j : ℝ) * t ^ j.1 := by rfl

/-! ### Part 2: Frozen rough paths and the stopped-path space $\Lambda_T$ -/

section FrozenRoughPathsAndLambda

private lemma ePVar_min_le {E : Type*} [SeminormedAddCommGroup E] {a b q : ℝ} (hq : 0 < q)
    (f : Set.Icc a b → Set.Icc a b → E) (t : Set.Icc a b) :
    ePVar q (fun u v ↦ f (min u t) (min v t)) ≤ ePVar q f := by
  rw [ePVar_def, ENNReal.rpow_inv_le_iff hq]
  refine iSup_le fun m ↦ iSup_le fun r ↦ iSup_le fun hr ↦ ?_
  rw [ePVar_def, ENNReal.rpow_inv_rpow hq.ne']
  exact le_iSup_of_le m (le_iSup_of_le (fun i ↦ min (r i) t)
    (le_iSup_of_le (fun _ _ hij ↦ min_le_min_right t (hr hij)) le_rfl))

private noncomputable def freezePRoughPath {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : PRoughPath d hp a b) (t : Set.Icc a b) : PRoughPath d hp a b where
  toFun u v := X.toFun (min u t) (min v t)
  hasFinitePVar := ⟨⟨fun u v ↦ X.hasFinitePVar.1.1 (min u t) (min v t),
      fun s u v ↦ X.hasFinitePVar.1.2 (min s t) (min u t) (min v t)⟩,
    fun k hk ↦ (ePVar_min_le (zero_lt_one.trans_le (one_le_div_of_le_floor hp hk))
      (fun u v ↦ X.toFun u v k) t).trans_lt (X.hasFinitePVar.2 k hk)⟩

private lemma dist_freezePRoughPath_le {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X Y : PRoughPath d hp a b) (t : Set.Icc a b) :
    dist (freezePRoughPath X t) (freezePRoughPath Y t) ≤ dist X Y := by
  rw [dist_pRoughPath_eq, dist_pRoughPath_eq]
  refine ENNReal.toReal_mono (ePVarDist_lt_top hp X.hasFinitePVar Y.hasFinitePVar).ne ?_
  rw [ePVarDist_def, ePVarDist_def]
  exact Finset.sum_le_sum fun k hk ↦
    ePVar_min_le (zero_lt_one.trans_le (one_le_div_of_le_floor hp (Finset.mem_filter.mp hk).2))
      (fun u v ↦ X.toFun u v k - Y.toFun u v k) t

private lemma smoothSignatureLevel_reparam {d : ℕ} {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∀ (k : ℕ) (s t : ℝ) (w : Fin k → Fin d),
      smoothSignatureLevel (fun r ↦ x (φ r)) k s t w = smoothSignatureLevel x k (φ s) (φ t) w
  | 0, _, _, _ => rfl
  | k + 1, s, t, w => by
    let F : ℝ → ℝ := fun r ↦ smoothSignatureLevel (fun u ↦ x (φ u)) (k + 1) s r w -
      smoothSignatureLevel x (k + 1) (φ s) (φ r) w
    have hderiv : ∀ r : ℝ, HasDerivAt F 0 r := fun r ↦ by
      have hxφ : ContDiff ℝ 1 (fun u ↦ x (φ u)) := hx.comp hφ
      have hc1 := cont_mul (continuous_smoothSignatureLevel hxφ k s (fun i ↦ w i.castSucc))
        ((continuous_apply (w (Fin.last k))).comp (hxφ.continuous_deriv le_rfl))
      have hd1 := intervalIntegral.integral_hasDerivAt_right (hc1.intervalIntegrable s r)
        (hc1.stronglyMeasurableAtFilter volume (𝓝 r)) hc1.continuousAt
      have hc2 := cont_mul (continuous_smoothSignatureLevel hx k (φ s) (fun i ↦ w i.castSucc))
        ((continuous_apply (w (Fin.last k))).comp (hx.continuous_deriv le_rfl))
      have hd2 := (intervalIntegral.integral_hasDerivAt_right (hc2.intervalIntegrable (φ s) (φ r))
        (hc2.stronglyMeasurableAtFilter volume (𝓝 (φ r))) hc2.continuousAt).comp r
        (hφ.differentiable one_ne_zero r).hasDerivAt
      have hchain : deriv (fun u ↦ x (φ u)) r (w (Fin.last k)) =
          deriv x (φ r) (w (Fin.last k)) * deriv φ r :=
        (hasDerivAt_coord_of_contDiff hxφ (w (Fin.last k)) r).unique
          ((hasDerivAt_coord_of_contDiff hx (w (Fin.last k)) (φ r)).comp r
            (hφ.differentiable one_ne_zero r).hasDerivAt)
      refine (hd1.fun_sub hd2).congr_deriv ?_
      dsimp only [Function.comp_apply]
      rw [smoothSignatureLevel_reparam hx hφ k s r (fun i ↦ w i.castSucc), hchain]; ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      (continuous_const.intervalIntegrable s t)
    rw [intervalIntegral.integral_zero, show F s = 0 by simp [F], sub_zero] at hint
    exact sub_eq_zero.mp hint.symm

private noncomputable def clampSlope (t₀ δ s : ℝ) : ℝ := min 1 (max 0 (1 - (s - t₀) / δ))

private noncomputable def smoothClamp (t₀ δ r : ℝ) : ℝ := t₀ + ∫ s in t₀..r, clampSlope t₀ δ s

private lemma continuous_clampSlope (t₀ δ : ℝ) : Continuous (clampSlope t₀ δ) :=
  (continuous_const (y := (1 : ℝ))).min ((continuous_const (y := (0 : ℝ))).max
    (cont_sub (continuous_const (y := (1 : ℝ)))
      (cont_div_const (cont_sub continuous_id (continuous_const (y := t₀))) δ)))

private lemma clampSlope_of_le {t₀ δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ t₀) :
    clampSlope t₀ δ s = 1 := by
  have h1 : (s - t₀) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hδ.le
  simp only [clampSlope]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]

private lemma clampSlope_of_ge {t₀ δ s : ℝ} (hδ : 0 < δ) (hs : t₀ + δ ≤ s) :
    clampSlope t₀ δ s = 0 := by
  have h1 : 1 ≤ (s - t₀) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  simp only [clampSlope]; rw [max_eq_left (by linarith), min_eq_right zero_le_one]

private lemma contDiff_smoothClamp (t₀ δ : ℝ) : ContDiff ℝ 1 (smoothClamp t₀ δ) := by
  have hc := continuous_clampSlope t₀ δ
  have hd : ∀ r, HasDerivAt (smoothClamp t₀ δ) (clampSlope t₀ δ r) r := fun r ↦
    ((hasDerivAt_const r t₀).fun_add
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t₀ r)
        (hc.stronglyMeasurableAtFilter volume (𝓝 r)) hc.continuousAt)).congr_deriv (zero_add _)
  exact contDiff_one_iff_deriv.mpr ⟨fun r ↦ (hd r).differentiableAt,
    by simpa only [funext fun r ↦ (hd r).deriv] using hc⟩

private lemma smoothClamp_sub_eq (t₀ δ u v : ℝ) :
    smoothClamp t₀ δ v - smoothClamp t₀ δ u = ∫ s in u..v, clampSlope t₀ δ s := by
  have hc := continuous_clampSlope t₀ δ
  dsimp only [smoothClamp]
  linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable t₀ u) (hc.intervalIntegrable u v)]

private lemma smoothClamp_sub_bounds (t₀ δ : ℝ) {u v : ℝ} (huv : u ≤ v) :
    0 ≤ smoothClamp t₀ δ v - smoothClamp t₀ δ u ∧
      smoothClamp t₀ δ v - smoothClamp t₀ δ u ≤ v - u := by
  have hnn : ∀ s, 0 ≤ clampSlope t₀ δ s := fun _ ↦ le_min zero_le_one (le_max_left 0 _)
  rw [smoothClamp_sub_eq]
  refine ⟨intervalIntegral.integral_nonneg huv fun s _ ↦ hnn s, ?_⟩
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := 1)
    fun s _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hnn s)]; exact min_le_left 1 _
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv), one_mul] at hbd
  exact (le_abs_self _).trans hbd

private lemma smoothClamp_of_le {t₀ δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ t₀) :
    smoothClamp t₀ δ r = r := by
  have hcongr : ∫ s in t₀..r, clampSlope t₀ δ s = ∫ _ in t₀..r, (1 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_ge hr] at hs; exact clampSlope_of_le hδ hs.2
  simp [smoothClamp, hcongr, intervalIntegral.integral_const, smul_eq_mul]

private lemma smoothClamp_of_ge {t₀ δ r : ℝ} (hδ : 0 < δ) (hr : t₀ + δ ≤ r) :
    smoothClamp t₀ δ r = smoothClamp t₀ δ (t₀ + δ) := by
  refine sub_eq_zero.mp ?_
  rw [smoothClamp_sub_eq]
  have hcongr : ∫ s in (t₀ + δ)..r, clampSlope t₀ δ s = ∫ _ in (t₀ + δ)..r, (0 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hr] at hs; exact clampSlope_of_ge hδ hs.1
  rw [hcongr, intervalIntegral.integral_zero]

private lemma abs_smoothClamp_sub_min_le (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    |smoothClamp t₀ δ r - min r t₀| ≤ δ := by
  rcases le_total r t₀ with hr | hr
  · rw [smoothClamp_of_le hδ hr, min_eq_left hr, sub_self, abs_zero]; exact hδ.le
  · rw [min_eq_right hr]
    have ht₀ : smoothClamp t₀ δ t₀ = t₀ := smoothClamp_of_le hδ le_rfl
    rcases le_total r (t₀ + δ) with hrδ | hrδ
    · obtain ⟨h0, h1⟩ := smoothClamp_sub_bounds t₀ δ hr
      rw [ht₀] at h0 h1; rw [abs_of_nonneg h0]; linarith
    · rw [smoothClamp_of_ge hδ hrδ]
      obtain ⟨h0, h1⟩ := smoothClamp_sub_bounds t₀ δ (by linarith : t₀ ≤ t₀ + δ)
      rw [ht₀] at h0 h1; rw [abs_of_nonneg h0]; linarith

private lemma min_sub_min_bounds (c : ℝ) {u v : ℝ} (huv : u ≤ v) :
    0 ≤ min v c - min u c ∧ min v c - min u c ≤ v - u := by
  refine ⟨sub_nonneg.mpr (min_le_min_right c huv), ?_⟩
  rcases le_total u c with hu | hu <;> rcases le_total v c with hv | hv
  · simp [min_eq_left hu, min_eq_left hv]
  · simp [min_eq_left hu, min_eq_right hv]; linarith
  · simp [le_antisymm (huv.trans hv) hu, le_antisymm hv (hu.trans huv)]
  · simp [min_eq_right hu, min_eq_right hv, huv]

private lemma smoothSignatureLevel_eq_one_of_eq_zero {d m : ℕ} (hm : m = 0)
    (x : ℝ → Fin d → ℝ) (s t : ℝ) (w : Fin m → Fin d) :
    smoothSignatureLevel x m s t w = 1 := by subst hm; rfl

private lemma reparam_freeze_straddle_le {d : ℕ} {p a b M β : ℝ} (hp : 1 ≤ p)
    {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) (hM : 0 ≤ M)
    (hbx : ∀ r ∈ Set.Icc a (b + 1), ‖deriv x r‖ ≤ M) {ψ : ℝ → ℝ} {X : PRoughPath d hp a b}
    (t : Set.Icc a b) (htβ : t.1 ≤ β) (hδ1 : β - t.1 ≤ 1)
    (hX : ∀ u v : Set.Icc a b, X.toFun u v = smoothSignature ⌊p⌋₊ x (ψ u.1) (ψ v.1))
    (hmem : ∀ r ∈ Set.Icc a b, ψ r ∈ Set.Icc a (b + 1))
    (hlip : ∀ {u v : ℝ}, u ≤ v → 0 ≤ ψ v - ψ u ∧ ψ v - ψ u ≤ v - u)
    (heq_le : ∀ r ≤ t.1, ψ r = r) (hconst_ge : ∀ r, β ≤ r → ψ r = ψ β)
    (k : Fin (⌊p⌋₊ + 1)) {u v : Set.Icc a b} (hut : u.1 < t.1) (htv : t.1 < v.1) :
    ‖X.toFun u v k - (freezePRoughPath (smoothPRoughPath hp a b x hx) t).toFun u v k‖ ≤
      ((k.1 + 1 : ℕ) : ℝ) * M ^ k.1 * (max (b - a) 1) ^ k.1 * (β - t.1) := by
  set δ : ℝ := β - t.1; have hδ0 : 0 ≤ δ := sub_nonneg.mpr htβ
  set D : ℝ := max (b - a) 1; have hD1 : 1 ≤ D := le_max_right _ _
  set Ck : ℝ := ((k.1 + 1 : ℕ) : ℝ) * M ^ k.1 * D ^ k.1
  set v' : ℝ := min v.1 β
  have htv' : t.1 ≤ v' := le_min htv.le htβ
  have hv'_mem : v' ∈ Set.Icc a b := ⟨t.2.1.trans htv', (min_le_left _ _).trans v.2.2⟩
  have hψv : ψ v.1 = ψ v' := by
    dsimp only [v']; rcases le_total v.1 β with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hconst_ge v.1 h]
  have hc := congrArg (fullTensorTrunc ⌊p⌋₊) (smoothFullSignature_chen hx (ψ u.1) (ψ t.1) (ψ v'))
  simp only [fullTensorTrunc_mul, fullTensorTrunc_smoothFullSignature] at hc
  rw [hX, hψv, ← hc, heq_le u.1 hut.le, heq_le t.1 le_rfl]
  change ‖tensorMul (smoothSignature ⌊p⌋₊ x u.1 t.1) (smoothSignature ⌊p⌋₊ x t.1 (ψ v')) k -
    smoothSignature ⌊p⌋₊ x (min u t).1 (min v t).1 k‖ ≤ Ck * δ
  rw [show (min u t).1 = u.1 from min_eq_left hut.le,
    show (min v t).1 = t.1 from min_eq_right htv.le]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ξ ↦ ?_
  rw [Pi.sub_apply, tensorMul_apply, Fin.sum_univ_castSucc, Real.norm_eq_abs]
  simp only [smoothSignature_apply]
  have hlast : smoothSignatureLevel x (Fin.last k.1).1 u.1 t.1 (fun i ↦ ξ ⟨i.1, by omega⟩) *
      smoothSignatureLevel x (k.1 - (Fin.last k.1).1) t.1 (ψ v')
        (fun i ↦ ξ ⟨(Fin.last k.1).1 + i.1, by omega⟩) =
      smoothSignatureLevel x k.1 u.1 t.1 ξ := by
    rw [smoothSignatureLevel_eq_one_of_eq_zero (m := k.1 - (Fin.last k.1).1) (by simp), mul_one]
    rfl
  rw [hlast, add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ M ^ k.1 * D ^ k.1 * δ) fun j _ ↦ ?_).trans ?_)
  · rw [abs_mul]; dsimp only [Fin.val_castSucc]
    have hA : |smoothSignatureLevel x j.1 u.1 t.1 (fun i ↦ ξ ⟨i.1, by omega⟩)| ≤
        M ^ j.1 * D ^ k.1 := by
      have h1 := (norm_le_pi_norm (smoothSignatureLevel x j.1 u.1 t.1)
        (fun i ↦ ξ ⟨i.1, by omega⟩)).trans
        (norm_smoothSignature_le_of_deriv_le hx hM hbx j.1 u.2.1 hut.le (t.2.2.trans (by linarith)))
      have h2 : (t.1 - u.1) ^ j.1 ≤ D ^ k.1 := (pow_le_pow_left₀ (sub_nonneg.mpr hut.le)
        ((by linarith [u.2.1, t.2.2] : t.1 - u.1 ≤ b - a).trans (le_max_left _ _)) j.1).trans
        (pow_le_pow_right₀ hD1 j.isLt.le)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hM j.1))
    have hB : |smoothSignatureLevel x (k.1 - j.1) t.1 (ψ v')
          (fun i ↦ ξ ⟨j.1 + i.1, by omega⟩)| ≤ M ^ (k.1 - j.1) * δ := by
      rw [← heq_le t.1 le_rfl]
      have hb1 := (norm_le_pi_norm (smoothSignatureLevel x (k.1 - j.1) (ψ t.1) (ψ v'))
        (fun i ↦ ξ ⟨j.1 + i.1, by omega⟩)).trans
        ((norm_smoothSignature_le_of_deriv_le hx hM hbx (k.1 - j.1) (hmem t.1 t.2).1
          (sub_nonneg.mp (hlip htv').1) (hmem v' hv'_mem).2).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hlip htv').1 (hlip htv').2 _)
            (pow_nonneg hM _)))
      have hpow_δ : (v' - t.1) ^ (k.1 - j.1) ≤ δ := (pow_le_pow_left₀ (sub_nonneg.mpr htv')
        (sub_le_sub_right (min_le_right v.1 β) t.1) _).trans
        ((pow_le_pow_of_le_one hδ0 hδ1 (by have := j.isLt; omega)).trans_eq (pow_one δ))
      exact hb1.trans (mul_le_mul_of_nonneg_left hpow_δ (pow_nonneg hM _))
    refine (mul_le_mul hA hB (abs_nonneg _) (by positivity)).trans_eq ?_
    calc M ^ j.1 * D ^ k.1 * (M ^ (k.1 - j.1) * δ)
        = (M ^ j.1 * M ^ (k.1 - j.1)) * D ^ k.1 * δ := by ring
      _ = M ^ k.1 * D ^ k.1 * δ := by rw [← pow_add, Nat.add_sub_of_le j.isLt.le]
  · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp only [Ck]; push_cast; nlinarith [show 0 ≤ M ^ k.1 * D ^ k.1 * δ by positivity]

private lemma reparam_freeze_non_straddle_le {d : ℕ} {p a b M β : ℝ} (hp : 1 ≤ p)
    {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) (hM : 0 ≤ M)
    (hbx : ∀ r ∈ Set.Icc a (b + 1), ‖deriv x r‖ ≤ M) {ψ : ℝ → ℝ} {X : PRoughPath d hp a b}
    (t : Set.Icc a b) (htβ : t.1 ≤ β)
    (hX : ∀ u v : Set.Icc a b, X.toFun u v = smoothSignature ⌊p⌋₊ x (ψ u.1) (ψ v.1))
    (hmem : ∀ r ∈ Set.Icc a b, ψ r ∈ Set.Icc a (b + 1))
    (hlip : ∀ {u v : ℝ}, u ≤ v → 0 ≤ ψ v - ψ u ∧ ψ v - ψ u ≤ v - u)
    (heq_le : ∀ r ≤ t.1, ψ r = r) (hconst_ge : ∀ r, β ≤ r → ψ r = ψ β)
    (k : Fin (⌊p⌋₊ + 1)) (hk1 : 1 ≤ k.1) {u v : Set.Icc a b} (huv : u ≤ v)
    (hnot : ¬ (u.1 < t.1 ∧ t.1 < v.1)) :
    ‖X.toFun u v k - (freezePRoughPath (smoothPRoughPath hp a b x hx) t).toFun u v k‖ ≤
      ((k.1 + 1 : ℕ) : ℝ) * M ^ k.1 * (max (b - a) 1) ^ k.1 *
        (max t.1 (min v.1 β) - max t.1 (min u.1 β)) ^ k.1 := by
  set Y := freezePRoughPath (smoothPRoughPath hp a b x hx) t
  set D : ℝ := max (b - a) 1
  set Ck : ℝ := ((k.1 + 1 : ℕ) : ℝ) * M ^ k.1 * D ^ k.1
  have hrhs_nn : 0 ≤ Ck * (max t.1 (min v.1 β) - max t.1 (min u.1 β)) ^ k.1 :=
    mul_nonneg (by positivity)
      (pow_nonneg (sub_nonneg.mpr (max_le_max_left t.1 (min_le_min_right β huv))) _)
  rcases le_or_gt v.1 t.1 with hvt | htv
  · have hu1 : u.1 ≤ t.1 := (show u.1 ≤ v.1 from huv).trans hvt
    have hzero : X.toFun u v k - Y.toFun u v k = 0 := by
      rw [hX]; change smoothSignature ⌊p⌋₊ x (ψ u.1) (ψ v.1) k -
        smoothSignature ⌊p⌋₊ x (min u t).1 (min v t).1 k = 0
      rw [heq_le u.1 hu1, heq_le v.1 hvt, show (min u t).1 = u.1 from min_eq_left hu1,
        show (min v t).1 = v.1 from min_eq_left hvt, sub_self]
    rw [hzero, norm_zero]; exact hrhs_nn
  · have htu : t.1 ≤ u.1 := not_lt.mp fun hut ↦ hnot ⟨hut, htv⟩
    have hY0 : Y.toFun u v k = 0 := by
      ext ξ; change smoothSignatureLevel x k.1 (min u t).1 (min v t).1 ξ = 0
      rw [show (min u t).1 = t.1 from min_eq_right htu,
        show (min v t).1 = t.1 from min_eq_right (htu.trans huv)]
      have hk_eq : k.1 = (k.1 - 1) + 1 := by omega
      revert ξ; rw [hk_eq]; exact smoothSignatureLevel_self_succ x _ t.1
    rcases le_or_gt β u.1 with hβu | huβ
    · have hX0 : X.toFun u v k = 0 := by
        rw [hX, hconst_ge u.1 hβu, hconst_ge v.1 (hβu.trans huv)]
        have hk_eq : k.1 = (k.1 - 1) + 1 := by omega
        ext ξ; change smoothSignatureLevel x k.1 _ _ ξ = 0
        revert ξ; rw [hk_eq]; exact smoothSignatureLevel_self_succ x _ (ψ β)
      rw [hX0, hY0, sub_zero, norm_zero]; exact hrhs_nn
    · set v' : ℝ := min v.1 β
      have huv' : u.1 ≤ v' := le_min huv huβ.le
      have hv'_mem : v' ∈ Set.Icc a b := ⟨u.2.1.trans huv', (min_le_left _ _).trans v.2.2⟩
      have hψv : ψ v.1 = ψ v' := by
        dsimp only [v']; rcases le_total v.1 β with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, hconst_ge v.1 h]
      have hw_eq : v' - u.1 = max t.1 (min v.1 β) - max t.1 (min u.1 β) := by
        dsimp only [v']
        rw [min_eq_left huβ.le, max_eq_right htu, max_eq_right (le_min htv.le htβ)]
      have hM_le : M ^ k.1 ≤ Ck := by
        have h1 : (1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) * D ^ k.1 :=
          one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos k.1)
            (one_le_pow₀ (le_max_right _ _))
        calc M ^ k.1 = M ^ k.1 * 1 := (mul_one _).symm
          _ ≤ M ^ k.1 * (((k.1 + 1 : ℕ) : ℝ) * D ^ k.1) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg hM _)
          _ = Ck := by ring
      rw [hY0, sub_zero, hX, hψv, ← hw_eq]
      exact ((norm_smoothSignature_le_of_deriv_le hx hM hbx k.1 (hmem u.1 u.2).1
        (sub_nonneg.mp (hlip huv').1) (hmem v' hv'_mem).2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hlip huv').1 (hlip huv').2 k.1)
          (pow_nonneg hM k.1))).trans
        (mul_le_mul_of_nonneg_right hM_le (pow_nonneg (sub_nonneg.mpr huv') _))

private lemma dist_reparam_freeze_le {d : ℕ} {p a b M β : ℝ} (hp : 1 ≤ p)
    {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) (hM : 0 ≤ M)
    (hbx : ∀ r ∈ Set.Icc a (b + 1), ‖deriv x r‖ ≤ M) {ψ : ℝ → ℝ} {X : PRoughPath d hp a b}
    (t : Set.Icc a b) (htβ : t.1 ≤ β) (hδ1 : β - t.1 ≤ 1)
    (hX : ∀ u v : Set.Icc a b, X.toFun u v = smoothSignature ⌊p⌋₊ x (ψ u.1) (ψ v.1))
    (hmem : ∀ r ∈ Set.Icc a b, ψ r ∈ Set.Icc a (b + 1))
    (hlip : ∀ {u v : ℝ}, u ≤ v → 0 ≤ ψ v - ψ u ∧ ψ v - ψ u ≤ v - u)
    (heq_le : ∀ r ≤ t.1, ψ r = r) (hconst_ge : ∀ r, β ≤ r → ψ r = ψ β) :
    dist X (freezePRoughPath (smoothPRoughPath hp a b x hx) t) ≤
      (∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
        2 * ((k.1 + 1 : ℕ) : ℝ) * M ^ k.1 * (max (b - a) 1) ^ k.1) * (β - t.1) := by
  set Y := freezePRoughPath (smoothPRoughPath hp a b x hx) t
  set δ : ℝ := β - t.1; have hδ0 : 0 ≤ δ := sub_nonneg.mpr htβ
  set D : ℝ := max (b - a) 1
  rw [dist_pRoughPath_eq, ePVarDist_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
  have hk_pos : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  set q : ℝ := p / (k.1 : ℝ)
  have hq1 : 1 ≤ q := one_le_div_of_le_floor hp hk1
  have hq : 0 < q := zero_lt_one.trans_le hq1
  have hqp : q ≤ p := div_le_self (zero_le_one.trans hp) (Nat.one_le_cast.mpr hk1)
  set Ck : ℝ := ((k.1 + 1 : ℕ) : ℝ) * M ^ k.1 * D ^ k.1
  have hCk : 0 ≤ Ck := by positivity
  rw [ePVar_def, ENNReal.rpow_inv_le_iff hq]
  refine iSup_le fun m ↦ iSup_le fun r ↦ iSup_le fun hr ↦ ?_
  let w : Fin (m + 1) → ℝ := fun i ↦ max t.1 (min (r i).1 β)
  have hw_mono : Monotone w := fun i j hij ↦ max_le_max_left t.1 (min_le_min_right β (hr hij))
  let S : Finset (Fin m) := Finset.univ.filter
    (fun i : Fin m ↦ (r i.castSucc).1 < t.1 ∧ t.1 < (r i.succ).1)
  have hS_card : S.card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
    have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · linarith [show (r i₁.succ).1 ≤ (r i₂.castSucc).1 from
        hr (Fin.succ_le_castSucc_iff.mpr hlt), h1.2, h2.1]
    · rfl
    · linarith [show (r i₂.succ).1 ≤ (r i₁.castSucc).1 from
        hr (Fin.succ_le_castSucc_iff.mpr hgt), h2.2, h1.1]
  have h_in_S : ∀ i ∈ S,
      (‖X.toFun (r i.castSucc) (r i.succ) k - Y.toFun (r i.castSucc) (r i.succ) k‖ₑ) ^ q ≤
        ENNReal.ofReal (Ck ^ q * δ ^ q) := fun i hi ↦ by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
    have hst := reparam_freeze_straddle_le hp hx hM hbx t htβ hδ1 hX hmem hlip heq_le
      hconst_ge k h1 h2
    rw [← ofReal_norm]
    exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hst) hq.le).trans_eq
      (by rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCk hδ0) hq.le, Real.mul_rpow hCk hδ0])
  have h_not_S : ∀ i ∈ Finset.univ.filter
      (fun i : Fin m ↦ ¬ ((r i.castSucc).1 < t.1 ∧ t.1 < (r i.succ).1)),
      (‖X.toFun (r i.castSucc) (r i.succ) k - Y.toFun (r i.castSucc) (r i.succ) k‖ₑ) ^ q ≤
        ENNReal.ofReal (Ck ^ q * (w i.succ - w i.castSucc) ^ p) := fun i hi ↦ by
    have hwi : 0 ≤ w i.succ - w i.castSucc := sub_nonneg.mpr (hw_mono (Fin.castSucc_le_succ i))
    have hns := reparam_freeze_non_straddle_le hp hx hM hbx t htβ hX hmem hlip heq_le
      hconst_ge k hk1 (hr (Fin.castSucc_le_succ i)) (Finset.mem_filter.mp hi).2
    rw [← ofReal_norm]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hns) hq.le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCk (pow_nonneg hwi _)) hq.le,
      Real.mul_rpow hCk (pow_nonneg hwi _), ← Real.rpow_natCast (w i.succ - w i.castSucc),
      ← Real.rpow_mul hwi, mul_div_cancel₀ p hk_pos.ne']
  have hsum_S : ∑ i ∈ S, (‖X.toFun (r i.castSucc) (r i.succ) k -
      Y.toFun (r i.castSucc) (r i.succ) k‖ₑ) ^ q ≤ ENNReal.ofReal (Ck ^ q * δ ^ q) :=
    (Finset.sum_le_sum h_in_S).trans ((Finset.sum_const _).trans_le
      ((nsmul_le_nsmul_left bot_le hS_card).trans_eq (one_nsmul _)))
  have hsum_w : ∑ i : Fin m, (w i.succ - w i.castSucc) ^ p ≤ δ ^ q := by
    have h1 : ∑ i : Fin m, (w i.succ - w i.castSucc) ^ p ≤ δ ^ p := by
      refine (sum_rpow_le_rpow_sum' (fun i ↦ sub_nonneg.mpr (hw_mono (Fin.castSucc_le_succ i)))
        hp).trans ?_
      rw [fin_sum_sub_telescope' w]
      exact Real.rpow_le_rpow (sub_nonneg.mpr (hw_mono (Fin.zero_le (Fin.last m))))
        (by dsimp [δ]; linarith [max_le htβ (min_le_right (r (Fin.last m)).1 β),
          show t.1 ≤ w 0 from le_max_left _ _]) (zero_le_one.trans hp)
    rcases hδ0.eq_or_lt with h0 | hpos
    · exact h1.trans_eq (by rw [← h0, Real.zero_rpow (zero_lt_one.trans_le hp).ne',
        Real.zero_rpow hq.ne'])
    · exact h1.trans (Real.rpow_le_rpow_of_exponent_ge hpos hδ1 hqp)
  have hsum_not_S : ∑ i ∈ Finset.univ.filter
      (fun i : Fin m ↦ ¬ ((r i.castSucc).1 < t.1 ∧ t.1 < (r i.succ).1)),
      (‖X.toFun (r i.castSucc) (r i.succ) k - Y.toFun (r i.castSucc) (r i.succ) k‖ₑ) ^ q ≤
        ENNReal.ofReal (Ck ^ q * δ ^ q) :=
    (Finset.sum_le_sum h_not_S).trans ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le).trans
      (by rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg hCk q)
            (Real.rpow_nonneg (sub_nonneg.mpr (hw_mono (Fin.castSucc_le_succ i))) p),
            ← Finset.mul_sum]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hsum_w (Real.rpow_nonneg hCk q))))
  rw [(Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin m ↦ (r i.castSucc).1 < t.1 ∧ t.1 < (r i.succ).1) _).symm]
  calc _ ≤ ENNReal.ofReal (Ck ^ q * δ ^ q) + ENNReal.ofReal (Ck ^ q * δ ^ q) :=
        add_le_add hsum_S hsum_not_S
    _ = ENNReal.ofReal (2 * (Ck ^ q * δ ^ q)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ q) * (Ck ^ q * δ ^ q)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hq1)
          (by positivity))
    _ = (ENNReal.ofReal (2 * ((k.1 + 1 : ℕ) : ℝ) * M ^ k.1 * D ^ k.1 * δ)) ^ q := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le]; congr 1
        have h2Ck : 2 * ((k.1 + 1 : ℕ) : ℝ) * M ^ k.1 * D ^ k.1 * δ = 2 * Ck * δ := by
          dsimp [Ck]; ring
        rw [h2Ck, Real.mul_rpow (by positivity) hδ0, Real.mul_rpow zero_le_two hCk, mul_assoc]

private lemma tendsto_smoothClamp_freezePRoughPath {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) (t : Set.Icc a b) :
    Tendsto (fun n : ℕ ↦ smoothPRoughPath hp a b
      (fun r ↦ x (smoothClamp t.1 (1 / ((n : ℝ) + 2)) r))
      (hx.comp (contDiff_smoothClamp t.1 (1 / ((n : ℝ) + 2)))))
      atTop (𝓝 (freezePRoughPath (smoothPRoughPath hp a b x hx) t)) := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx.continuous_deriv le_rfl).continuousOn (s := Set.Icc a (b + 1))
  set M : ℝ := max M0 0
  have hbx : ∀ r ∈ Set.Icc a (b + 1), ‖deriv x r‖ ≤ M := fun r hr ↦
    (hM0 r hr).trans (le_max_left _ _)
  set K : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
    2 * ((k.1 + 1 : ℕ) : ℝ) * M ^ k.1 * (max (b - a) 1) ^ k.1
  have hdist_n : ∀ n : ℕ,
      dist (smoothPRoughPath hp a b (fun r ↦ x (smoothClamp t.1 (1 / ((n : ℝ) + 2)) r))
        (hx.comp (contDiff_smoothClamp t.1 (1 / ((n : ℝ) + 2)))))
        (freezePRoughPath (smoothPRoughPath hp a b x hx) t) ≤ K * (1 / ((n : ℝ) + 2)) := fun n ↦ by
    set δ : ℝ := 1 / ((n : ℝ) + 2); have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hreparam : ∀ u v : Set.Icc a b,
        (smoothPRoughPath hp a b (fun r ↦ x (smoothClamp t.1 δ r))
          (hx.comp (contDiff_smoothClamp t.1 δ))).toFun u v =
          smoothSignature ⌊p⌋₊ x (smoothClamp t.1 δ u.1) (smoothClamp t.1 δ v.1) := fun u v ↦ by
      ext k w; exact smoothSignatureLevel_reparam hx (contDiff_smoothClamp t.1 δ) k.1 u.1 v.1 w
    have hmem : ∀ r ∈ Set.Icc a b, smoothClamp t.1 δ r ∈ Set.Icc a (b + 1) := fun r hr ↦
      ⟨by linarith [smoothClamp_of_le hδ t.2.1, (smoothClamp_sub_bounds t.1 δ hr.1).1],
       by linarith [(abs_le.mp (abs_smoothClamp_sub_min_le t.1 hδ r)).2, min_le_right r t.1,
         t.2.2, hδ1]⟩
    simpa only [add_sub_cancel_left] using dist_reparam_freeze_le hp hx (le_max_right _ _) hbx t
      (by linarith : t.1 ≤ t.1 + δ) (by linarith : (t.1 + δ) - t.1 ≤ 1)
      hreparam hmem (fun huv ↦ smoothClamp_sub_bounds t.1 δ huv)
      (fun r hr ↦ smoothClamp_of_le hδ hr) (fun r hr ↦ smoothClamp_of_ge hδ hr)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K + 1) / ε); refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlt1 : K * (1 / ((n : ℝ) + 2)) < (K + 1) / ((n : ℝ) + 2) := by
    rw [mul_one_div]; exact div_lt_div_of_pos_right (by linarith) hn_pos
  have h1 : (K + 1) / ε < (n : ℝ) + 2 :=
    hN₀.trans_le (by exact_mod_cast le_trans hn (Nat.le_add_right n 2))
  exact (hdist_n n).trans_lt (hlt1.trans ((div_lt_iff₀ hn_pos).mpr
    (by linarith [(div_lt_iff₀ hε).mp h1])))

private lemma freezePRoughPath_mem_geometric {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : GeometricPRoughPath d hp a b) (t : Set.Icc a b) :
    freezePRoughPath X.1 t ∈ geometricPRoughPathSet d hp a b := by
  have hcont : Continuous (fun Y : PRoughPath d hp a b ↦ freezePRoughPath Y t) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun Y₁ Y₂ ↦ by
      simpa only [NNReal.coe_one, one_mul] using dist_freezePRoughPath_le Y₁ Y₂ t).continuous
  obtain ⟨Z, hZ_mem, hZ_tend⟩ := mem_closure_iff_seq_limit.mp X.2
  refine isClosed_closure.mem_of_tendsto ((hcont.tendsto X.1).comp hZ_tend)
    (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨x, hx, hZ_eq⟩ := hZ_mem n; dsimp only [Function.comp_apply]; rw [hZ_eq]
  exact mem_closure_of_tendsto (tendsto_smoothClamp_freezePRoughPath hp hx t)
    (Eventually.of_forall fun m ↦ ⟨_, hx.comp (contDiff_smoothClamp t.1 _), rfl⟩)

/-- Frozen geometric $p$-rough path $\mathbf{X}^t \in \mathscr{C}^p_g([a, b], \mathbb{R}^d)$
stopped at $t \in [a, b]$, with $\mathbf{X}^t_{u, v} = \mathbf{X}_{\min(u, t), \min(v, t)}$. -/
noncomputable def freezeRoughPath {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : GeometricPRoughPath d hp a b) (t : Set.Icc a b) : GeometricPRoughPath d hp a b :=
  ⟨freezePRoughPath X.1 t, freezePRoughPath_mem_geometric X t⟩

@[simp, grind =]
theorem freezeRoughPath_toFun {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : GeometricPRoughPath d hp a b) (t u v : Set.Icc a b) :
    (freezeRoughPath X t).1.toFun u v = X.1.toFun (min u t) (min v t) := by rfl

@[simp, grind =]
theorem freezeRoughPath_right {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : GeometricPRoughPath d hp a b) (hab : a ≤ b) :
    freezeRoughPath X ⟨b, Set.right_mem_Icc.mpr hab⟩ = X := by
  apply Subtype.ext; ext u v k w
  simp [show min u ⟨b, Set.right_mem_Icc.mpr hab⟩ = u from min_eq_left u.2.2,
    show min v ⟨b, Set.right_mem_Icc.mpr hab⟩ = v from min_eq_left v.2.2]

/-- Freezing at a fixed time $t \in [a, b]$ is $1$-Lipschitz on `GeometricPRoughPath d hp a b`. -/
theorem dist_freezeRoughPath_le {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X Y : GeometricPRoughPath d hp a b) (t : Set.Icc a b) :
    dist (freezeRoughPath X t) (freezeRoughPath Y t) ≤ dist X Y :=
  dist_freezePRoughPath_le X.1 Y.1 t

private lemma continuous_freezeRoughPath_smooth {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) :
    Continuous (fun t : Set.Icc a b ↦
      freezeRoughPath (smoothGeometricPRoughPath hp a b x hx) t) := by
  refine Metric.continuous_iff.mpr fun t₀ ε hε ↦ ?_
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx.continuous_deriv le_rfl).continuousOn (s := Set.Icc a (b + 1))
  set M : ℝ := max M0 0
  have hbx : ∀ r ∈ Set.Icc a (b + 1), ‖deriv x r‖ ≤ M := fun r hr ↦
    (hM0 r hr).trans (le_max_left _ _)
  set K : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
    2 * ((k.1 + 1 : ℕ) : ℝ) * M ^ k.1 * (max (b - a) 1) ^ k.1 + 1
  have hK : 0 < K := by
    linarith [show 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
      2 * ((k.1 + 1 : ℕ) : ℝ) * M ^ k.1 * (max (b - a) 1) ^ k.1 from
      Finset.sum_nonneg fun _ _ ↦ by positivity]
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun t ht ↦ ?_⟩
  have hdist_ord : ∀ s₁ s₂ : Set.Icc a b, s₁ ≤ s₂ → s₂.1 - s₁.1 ≤ 1 →
      dist (freezeRoughPath (smoothGeometricPRoughPath hp a b x hx) s₂)
        (freezeRoughPath (smoothGeometricPRoughPath hp a b x hx) s₁) ≤ (K - 1) * (s₂.1 - s₁.1) :=
      fun s₁ s₂ hs hle1 ↦ by
    change dist (freezePRoughPath (smoothPRoughPath hp a b x hx) s₂)
      (freezePRoughPath (smoothPRoughPath hp a b x hx) s₁) ≤ _
    simpa only [K, add_sub_cancel_right] using dist_reparam_freeze_le hp hx (le_max_right _ _) hbx
      s₁ hs hle1 (fun _ _ ↦ rfl)
      (fun r hr ↦ ⟨le_min hr.1 s₂.2.1, (min_le_right r s₂.1).trans (s₂.2.2.trans (by linarith))⟩)
      (min_sub_min_bounds s₂.1) (fun r hr ↦ min_eq_left (hr.trans hs))
      (fun r hr ↦ by rw [min_eq_right hr, min_self])
  have hdt_lt : |t.1 - t₀.1| < min 1 (ε / K) := by rwa [Subtype.dist_eq, Real.dist_eq] at ht
  have hdt_bd : dist (freezeRoughPath (smoothGeometricPRoughPath hp a b x hx) t)
      (freezeRoughPath (smoothGeometricPRoughPath hp a b x hx) t₀) ≤ (K - 1) * |t.1 - t₀.1| := by
    rcases le_total t.1 t₀.1 with hle | hle
    · rw [dist_comm, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact hdist_ord t t₀ hle
        (by linarith [abs_of_nonpos (sub_nonpos.mpr hle), min_le_left 1 (ε / K)])
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hdist_ord t₀ t hle
        (by linarith [abs_of_nonneg (sub_nonneg.mpr hle), min_le_left 1 (ε / K)])
  calc dist _ _ ≤ K * |t.1 - t₀.1| :=
        hdt_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    _ < K * (ε / K) := mul_lt_mul_of_pos_left (hdt_lt.trans_le (min_le_right _ _)) hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Joint continuity of the rough-path freezing map $(X, t) \mapsto X^t$ on
$\mathscr{C}^p_g([a, b], \mathbb{R}^d) \times [a, b]$. -/
theorem continuous_freezeRoughPath {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p} :
    Continuous (fun q : GeometricPRoughPath d hp a b × Set.Icc a b ↦ freezeRoughPath q.1 q.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨X₀, t₀⟩ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨Z, hZ_mem, hZ_tend⟩ := mem_closure_iff_seq_limit.mp X₀.2
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hZ_tend (ε / 4) (by positivity)
  obtain ⟨x, hx, hZ_eq⟩ := hZ_mem N₀
  let Sx : GeometricPRoughPath d hp a b := smoothGeometricPRoughPath hp a b x hx
  have hSx : dist Sx X₀ < ε / 4 := by
    change dist (smoothPRoughPath hp a b x hx) X₀.1 < ε / 4; rw [hZ_eq.symm]; exact hN₀ N₀ le_rfl
  obtain ⟨δt, hδt, hcont_t⟩ := Metric.continuousAt_iff.mp
    (continuous_freezeRoughPath_smooth hp hx).continuousAt (ε / 4) (by positivity)
  refine ⟨min (ε / 4) δt, lt_min (by positivity) hδt, fun ⟨X, t⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  have hdX : dist X X₀ < ε / 4 := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdt : dist t t₀ < δt := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have h2 := dist_freezeRoughPath_le X₀ Sx t; rw [dist_comm X₀ Sx] at h2
  linarith [dist_freezeRoughPath_le X X₀ t, h2, hcont_t hdt, dist_freezeRoughPath_le Sx X₀ t₀,
    dist_triangle (freezeRoughPath X t) (freezeRoughPath X₀ t) (freezeRoughPath X₀ t₀),
    dist_triangle (freezeRoughPath X₀ t) (freezeRoughPath Sx t) (freezeRoughPath X₀ t₀),
    dist_triangle (freezeRoughPath Sx t) (freezeRoughPath Sx t₀) (freezeRoughPath X₀ t₀)]

/-- Full signature of the frozen rough path $\mathbf{X}^t$ over $[a, b]$ equals the full signature
of $\mathbf{X}$ from $a$ to $t$: $S(\mathbf{X}^t)_{a, b} = S(\mathbf{X})_{a, t}$. -/
theorem roughSignature_freezeRoughPath {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : GeometricPRoughPath d hp a b) (hab : a ≤ b) (t : Set.Icc a b) :
    roughSignature (freezeRoughPath X t) ⟨a, Set.left_mem_Icc.mpr hab⟩
      ⟨b, Set.right_mem_Icc.mpr hab⟩ =
      roughSignature X ⟨a, Set.left_mem_Icc.mpr hab⟩ t := by
  let a_pt : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab⟩
  let b_pt : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab⟩
  have hsmooth : ∀ (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x),
      roughSignature (freezeRoughPath (smoothGeometricPRoughPath hp a b x hx) t) a_pt b_pt =
        roughSignature (smoothGeometricPRoughPath hp a b x hx) a_pt t := fun x hx ↦ by
    funext k w
    let Yn : ℕ → GeometricPRoughPath d hp a b := fun n ↦
      smoothGeometricPRoughPath hp a b (fun r ↦ x (smoothClamp t.1 (1 / ((n : ℝ) + 2)) r))
        (hx.comp (contDiff_smoothClamp t.1 (1 / ((n : ℝ) + 2))))
    have hYn_val : Tendsto (fun n ↦ (Yn n).1) atTop
        (𝓝 (freezeRoughPath (smoothGeometricPRoughPath hp a b x hx) t).1) :=
      tendsto_smoothClamp_freezePRoughPath hp hx t
    have hLHS := (((continuous_apply w).comp
      (continuous_roughSignature_level hp a_pt b_pt k)).tendsto _).comp
      (tendsto_subtype_rng.mpr hYn_val)
    have hYn_eq : ∀ n : ℕ, roughSignature (Yn n) a_pt b_pt k w =
        smoothSignatureLevel x k a (smoothClamp t.1 (1 / ((n : ℝ) + 2)) b) w := fun n ↦ by
      dsimp only [Yn]
      rw [roughSignature_smooth hp (fun r ↦ x (smoothClamp t.1 (1 / ((n : ℝ) + 2)) r))
        (hx.comp (contDiff_smoothClamp t.1 _)) a_pt b_pt,
        smoothFullSignature_apply, smoothSignatureLevel_reparam hx (contDiff_smoothClamp t.1 _),
        smoothClamp_of_le (by positivity) t.2.1]
    have hclamp_tend : Tendsto (fun n : ℕ ↦ smoothClamp t.1 (1 / ((n : ℝ) + 2)) b) atTop
        (𝓝 t.1) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hbd := abs_smoothClamp_sub_min_le t.1 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2)) b
      rw [min_eq_right t.2.2] at hbd; rw [Real.dist_eq]
      exact hbd.trans_lt ((one_div_lt (by positivity) hε).mpr
        (hN₀.trans_le (by exact_mod_cast le_trans hn (Nat.le_add_right n 2))))
    have hRHS : Tendsto (fun n ↦ roughSignature (Yn n) a_pt b_pt k w) atTop
        (𝓝 (roughSignature (smoothGeometricPRoughPath hp a b x hx) a_pt t k w)) := by
      simp_rw [hYn_eq, roughSignature_smooth hp x hx a_pt t, smoothFullSignature_apply]
      exact ((continuous_smoothSignatureLevel hx k a w).tendsto t.1).comp hclamp_tend
    exact tendsto_nhds_unique hLHS hRHS
  obtain ⟨Z, hZ_mem, hZ_tend⟩ := mem_closure_iff_seq_limit.mp X.2
  choose xn hxn hZ_eq using hZ_mem
  let Xn : ℕ → GeometricPRoughPath d hp a b := fun n ↦
    smoothGeometricPRoughPath hp a b (xn n) (hxn n)
  have hXn_tend : Tendsto Xn atTop (𝓝 X) := tendsto_subtype_rng.mpr
    ((show (fun n ↦ (Xn n).1) = Z from funext fun n ↦ (hZ_eq n).symm) ▸ hZ_tend)
  funext k w
  have hc : Continuous (fun Y : GeometricPRoughPath d hp a b ↦
      roughSignature (freezeRoughPath Y t) a_pt b_pt k w) :=
    ((continuous_apply w).comp (continuous_roughSignature_level hp a_pt b_pt k)).comp
      (continuous_freezeRoughPath.comp (continuous_id.prodMk continuous_const))
  exact tendsto_nhds_unique ((hc.tendsto X).comp hXn_tend)
    ((((continuous_apply w).comp (continuous_roughSignature_level hp a_pt t k)).tendsto X).comp
      hXn_tend |>.congr' (Eventually.of_forall fun n ↦
        (congrFun (congrFun (hsmooth (xn n) (hxn n)) k) w).symm))

/-- Stopped-path space $\Lambda_T \subseteq \mathscr{C}^p_g([0, T], \mathbb{R}^{1 + d}) \times
[0, T]$ consisting of pairs $(\widehat{\mathbf{X}}^t, t)$ for
$\widehat{\mathbf{X}} \in \widehat{\Omega}^p([0, T], \mathbb{R}^d)$ and $t \in [0, T]$. -/
@[expose] def LambdaRoughPath (d : ℕ) {p : ℝ} (hp : 1 ≤ p) (T : ℝ) : Type :=
  { q : GeometricPRoughPath (1 + d) hp 0 T × Set.Icc (0 : ℝ) T //
    ∃ X : TimeAugGeometricPRoughPath d hp 0 T, q.1 = freezeRoughPath X.toGeometric q.2 }

lemma lambdaRoughPath_def (d : ℕ) {p : ℝ} (hp : 1 ≤ p) (T : ℝ) :
    LambdaRoughPath d hp T =
      { q : GeometricPRoughPath (1 + d) hp 0 T × Set.Icc (0 : ℝ) T //
        ∃ X : TimeAugGeometricPRoughPath d hp 0 T,
          q.1 = freezeRoughPath X.toGeometric q.2 } := by rfl

/-- Subspace metric on the stopped-path space $\Lambda_T$. -/
noncomputable instance instMetricSpaceLambdaRoughPath (d : ℕ) {p : ℝ} (hp : 1 ≤ p) (T : ℝ) :
    MetricSpace (LambdaRoughPath d hp T) :=
  inferInstanceAs (MetricSpace
    { q : GeometricPRoughPath (1 + d) hp 0 T × Set.Icc (0 : ℝ) T //
      ∃ X : TimeAugGeometricPRoughPath d hp 0 T, q.1 = freezeRoughPath X.toGeometric q.2 })

/-- Canonical stopping map $(\widehat{\mathbf{X}}, t) \mapsto (\widehat{\mathbf{X}}^t, t)$ from
$\widehat{\Omega}^p([0, T], \mathbb{R}^d) \times [0, T]$ onto $\Lambda_T$. -/
noncomputable def restrictToLambda {d : ℕ} {p T : ℝ} {hp : 1 ≤ p}
    (q : TimeAugGeometricPRoughPath d hp 0 T × Set.Icc (0 : ℝ) T) : LambdaRoughPath d hp T :=
  ⟨(freezeRoughPath q.1.toGeometric q.2, q.2), ⟨q.1, rfl⟩⟩

lemma restrictToLambda_def {d : ℕ} {p T : ℝ} {hp : 1 ≤ p}
    (q : TimeAugGeometricPRoughPath d hp 0 T × Set.Icc (0 : ℝ) T) :
    restrictToLambda q = ⟨(freezeRoughPath q.1.toGeometric q.2, q.2), ⟨q.1, rfl⟩⟩ := by rfl

@[simp, grind =]
theorem restrictToLambda_val {d : ℕ} {p T : ℝ} {hp : 1 ≤ p}
    (q : TimeAugGeometricPRoughPath d hp 0 T × Set.Icc (0 : ℝ) T) :
    (restrictToLambda q).1 = (freezeRoughPath q.1.toGeometric q.2, q.2) := by rfl

/-- Continuity of the stopping map `restrictToLambda` onto $\Lambda_T$. -/
theorem continuous_restrictToLambda {d : ℕ} {p T : ℝ} {hp : 1 ≤ p} :
    Continuous (restrictToLambda (d := d) (p := p) (T := T) (hp := hp)) :=
  ((continuous_freezeRoughPath.comp
    (((continuous_timeAug_toGeometric d hp).comp continuous_fst).prodMk continuous_snd)).prodMk
    continuous_snd).subtype_mk _

end FrozenRoughPathsAndLambda

/-! ### Part 3: Iterated Cauchy time-integral identity and point separation on $\Lambda_T$ -/

section IteratedTimeIntegralAndUniqueness

private lemma continuous_pairing_projIcc {d : ℕ} {p T : ℝ} (hp : 1 ≤ p)
    (X : TimeAugGeometricPRoughPath d hp 0 T) (l : DualTensor (1 + d)) (hT : 0 ≤ T) :
    Continuous (fun u : ℝ ↦ tensorPairing l
      (roughSignature X.toGeometric ⟨0, Set.left_mem_Icc.mpr hT⟩ (Set.projIcc 0 T hT u))) :=
  (continuous_tensorPairing l).comp <| continuous_pi fun k ↦ continuous_pi fun w ↦
    ((continuous_apply w).comp
      (continuous_roughSignature_time hp X.toGeometric ⟨0, Set.left_mem_Icc.mpr hT⟩ k)).comp
      continuous_projIcc

/-- **Iterated Cauchy time-integral identity** for time-augmented geometric $p$-rough paths:
$\int_0^t \frac{(t - u)^m}{m!}\,\langle l, S(\widehat{\mathbf{X}})_{0, u}\rangle\,\mathrm{d}u =
\langle \mathrm{timeExtend}^{m + 1}(l), S(\widehat{\mathbf{X}})_{0, t}\rangle$. -/
theorem integral_pow_mul_tensorPairing_timeAug {d : ℕ} {p T : ℝ} (hp : 1 ≤ p)
    (X : TimeAugGeometricPRoughPath d hp 0 T) (l : DualTensor (1 + d)) (m : ℕ)
    (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) :
    ∫ u in (0 : ℝ)..t.1, ((t.1 - u) ^ m / (m.factorial : ℝ)) *
        tensorPairing l (roughSignature X.toGeometric ⟨0, Set.left_mem_Icc.mpr hT⟩
          (Set.projIcc 0 T hT u)) =
      tensorPairing ((timeExtend^[m + 1]) l)
        (roughSignature X.toGeometric ⟨0, Set.left_mem_Icc.mpr hT⟩ t) := by
  let z_pt : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT⟩
  induction m generalizing l with
  | zero =>
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add,
      Function.iterate_one] using integral_tensorPairing_timeAug_eq_timeExtend hp X l hT t
  | succ m ih =>
    let F : ℝ → ℝ := fun u ↦ tensorPairing l
      (roughSignature X.toGeometric z_pt (Set.projIcc 0 T hT u))
    have hF_cont : Continuous F := continuous_pairing_projIcc hp X l hT
    let G : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, F s
    have hG_deriv : ∀ u : ℝ, HasDerivAt G (F u) u := fun u ↦
      intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 u)
        (hF_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hF_cont.continuousAt
    have hG_cont : Continuous G := Differentiable.continuous fun u ↦ (hG_deriv u).differentiableAt
    let H : ℝ → ℝ := fun u ↦ ((t.1 - u) ^ (m + 1) / ((m + 1).factorial : ℝ)) * G u
    have hH_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) t.1, HasDerivAt H
        (-(((t.1 - u) ^ m / (m.factorial : ℝ)) * G u) +
          ((t.1 - u) ^ (m + 1) / ((m + 1).factorial : ℝ)) * F u) u := fun u _ ↦ by
      have hsub : HasDerivAt (fun r : ℝ ↦ t.1 - r) (-1) u :=
        ((hasDerivAt_const u t.1).fun_sub (hasDerivAt_id u)).congr_deriv (zero_sub 1)
      have hd1 : HasDerivAt (fun r : ℝ ↦ (t.1 - r) ^ (m + 1) / ((m + 1).factorial : ℝ))
          (-((t.1 - u) ^ m / (m.factorial : ℝ))) u := by
        refine (((hasDerivAt_pow (m + 1) (t.1 - u)).comp u hsub).div_const
          ((m + 1).factorial : ℝ)).congr_deriv ?_
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hm1]
      exact (hd1.mul (hG_deriv u)).congr_deriv (by ring)
    have hcont1 : Continuous (fun u : ℝ ↦ -(((t.1 - u) ^ m / (m.factorial : ℝ)) * G u)) :=
      continuous_neg.comp (cont_mul (cont_div_const
        ((continuous_pow m).comp (cont_sub (continuous_const (y := t.1)) continuous_id))
        (m.factorial : ℝ)) hG_cont)
    have hcont2 : Continuous (fun u : ℝ ↦ ((t.1 - u) ^ (m + 1) / ((m + 1).factorial : ℝ)) * F u) :=
      cont_mul (cont_div_const
        ((continuous_pow (m + 1)).comp (cont_sub (continuous_const (y := t.1)) continuous_id))
        ((m + 1).factorial : ℝ)) hF_cont
    have hint_sum := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
      ((cont_add hcont1 hcont2).intervalIntegrable 0 t.1)
    rw [show H t.1 = 0 by simp [H], show H 0 = 0 by simp [H, G], sub_self,
      intervalIntegral.integral_add (hcont1.intervalIntegrable 0 t.1)
        (hcont2.intervalIntegrable 0 t.1), intervalIntegral.integral_neg] at hint_sum
    have heq_int : ∫ u in (0 : ℝ)..t.1, ((t.1 - u) ^ (m + 1) / ((m + 1).factorial : ℝ)) * F u =
        ∫ u in (0 : ℝ)..t.1, ((t.1 - u) ^ m / (m.factorial : ℝ)) * G u := by linarith
    have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) t.1,
        ((t.1 - u) ^ m / (m.factorial : ℝ)) * G u = ((t.1 - u) ^ m / (m.factorial : ℝ)) *
          tensorPairing (timeExtend l)
            (roughSignature X.toGeometric z_pt (Set.projIcc 0 T hT u)) := fun u hu ↦ by
      rw [Set.uIcc_of_le t.2.1] at hu
      have hu_mem : u ∈ Set.Icc (0 : ℝ) T := ⟨hu.1, hu.2.trans t.2.2⟩
      congr 1; simpa only [G, F, Set.projIcc_of_mem hT hu_mem] using
        integral_tensorPairing_timeAug_eq_timeExtend hp X l hT ⟨u, hu_mem⟩
    rw [show (∫ u in (0 : ℝ)..t.1, ((t.1 - u) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        tensorPairing l (roughSignature X.toGeometric z_pt (Set.projIcc 0 T hT u))) =
      ∫ u in (0 : ℝ)..t.1, ((t.1 - u) ^ (m + 1) / ((m + 1).factorial : ℝ)) * F u from rfl,
      heq_int, intervalIntegral.integral_congr hcongr, ih (timeExtend l),
      ← Function.iterate_succ_apply timeExtend (m + 1) l]

private lemma eq_zero_on_Icc_of_shifted_moments_zero {t₀ : ℝ} (ht₀ : 0 < t₀) {g : ℝ → ℝ}
    (hg : Continuous g) (hmom : ∀ m : ℕ, ∫ u in (0 : ℝ)..t₀, (t₀ - u) ^ m * g u = 0) :
    ∀ u ∈ Set.Icc (0 : ℝ) t₀, g u = 0 := by
  have hgsq : Continuous (fun u : ℝ ↦ (g u) ^ 2) := cont_mul hg hg |>.congr fun _ ↦ (sq _).symm
  have hshift : ∀ k m : ℕ, ∫ u in (0 : ℝ)..t₀, u ^ k * ((t₀ - u) ^ m * g u) = 0 := by
    intro k; induction k with
    | zero => intro m; simpa only [pow_zero, one_mul] using hmom m
    | succ k ih =>
      intro m
      have hc1 : Continuous (fun u : ℝ ↦ t₀ * (u ^ k * ((t₀ - u) ^ m * g u))) :=
        cont_mul (continuous_const (y := t₀)) (cont_mul (continuous_pow k)
          (cont_mul ((continuous_pow m).comp (cont_sub (continuous_const (y := t₀)) continuous_id))
            hg))
      have hc2 : Continuous (fun u : ℝ ↦ u ^ k * ((t₀ - u) ^ (m + 1) * g u)) :=
        cont_mul (continuous_pow k)
          (cont_mul ((continuous_pow (m + 1)).comp
            (cont_sub (continuous_const (y := t₀)) continuous_id)) hg)
      have hfun : (fun u : ℝ ↦ u ^ (k + 1) * ((t₀ - u) ^ m * g u)) =
          fun u ↦ t₀ * (u ^ k * ((t₀ - u) ^ m * g u)) - u ^ k * ((t₀ - u) ^ (m + 1) * g u) :=
        funext fun _ ↦ by ring
      rw [hfun, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t₀)
        (hc2.intervalIntegrable 0 t₀), intervalIntegral.integral_const_mul, ih m, ih (m + 1),
        mul_zero, sub_self]
  have hpoly : ∀ P : Polynomial ℝ, ∫ u in (0 : ℝ)..t₀, P.eval u * g u = 0 := fun P ↦
    Polynomial.induction_on' P
      (fun p q hp0 hq0 ↦ by
        have hfun : (fun u : ℝ ↦ (p + q).eval u * g u) =
            fun u ↦ p.eval u * g u + q.eval u * g u :=
          funext fun _ ↦ by rw [Polynomial.eval_add, add_mul]
        rw [hfun, intervalIntegral.integral_add ((cont_mul p.continuous hg).intervalIntegrable 0 t₀)
          ((cont_mul q.continuous hg).intervalIntegrable 0 t₀), hp0, hq0, add_zero])
      (fun n a ↦ by
        have hfun : (fun u : ℝ ↦ (Polynomial.monomial n a).eval u * g u) =
            fun u ↦ a * (u ^ n * ((t₀ - u) ^ 0 * g u)) :=
          funext fun _ ↦ by rw [Polynomial.eval_monomial, pow_zero, one_mul, mul_assoc]
        rw [hfun, intervalIntegral.integral_const_mul, hshift n 0, mul_zero])
  have hsq : ∫ u in (0 : ℝ)..t₀, (g u) ^ 2 = 0 := by
    set I : ℝ := ∫ u in (0 : ℝ)..t₀, (g u) ^ 2
    have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg ht₀.le fun u _ ↦ sq_nonneg (g u)
    by_contra hne
    have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hne)
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
      (s := Set.Icc (0 : ℝ) t₀)
    set M : ℝ := max M0 0 + 1; have hM_pos : 0 < M := by positivity
    have hbg : ∀ u ∈ Set.Icc (0 : ℝ) t₀, |g u| ≤ M := fun u hu ↦
      (Real.norm_eq_abs (g u) ▸ hM0 u hu).trans
        ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
    set δ : ℝ := I / (2 * M * t₀); have hδ_pos : 0 < δ := div_pos hI_pos (by positivity)
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 t₀ g hg.continuousOn δ hδ_pos
    have hI_eq : I = ∫ u in (0 : ℝ)..t₀, (g u - P.eval u) * g u := by
      have hcongr : (fun u : ℝ ↦ (g u - P.eval u) * g u) =
          fun u ↦ (g u) ^ 2 - P.eval u * g u := funext fun _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_sub (hgsq.intervalIntegrable 0 t₀)
        ((cont_mul P.continuous hg).intervalIntegrable 0 t₀), hpoly P, sub_zero]
    have hint_le : ∀ u ∈ Set.uIoc (0 : ℝ) t₀, ‖(g u - P.eval u) * g u‖ ≤ δ * M := fun u hu ↦ by
      rw [Set.uIoc_of_le ht₀.le] at hu
      rw [Real.norm_eq_abs, abs_mul, abs_sub_comm (g u) (P.eval u)]
      exact mul_le_mul (hP u ⟨hu.1.le, hu.2⟩).le (hbg u ⟨hu.1.le, hu.2⟩) (abs_nonneg _) hδ_pos.le
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hint_le
    rw [← hI_eq, Real.norm_eq_abs, abs_of_nonneg hI_nn, sub_zero, abs_of_pos ht₀] at hbd
    have hcalc : δ * M * t₀ = I / 2 := by dsimp only [δ]; field_simp [hM_pos.ne', ht₀.ne']
    linarith
  intro u₀ hu₀; by_contra hgu₀
  set c : ℝ := (g u₀) ^ 2 / 2; have hc_pos : 0 < c := half_pos (sq_pos_of_ne_zero hgu₀)
  obtain ⟨r, hr_pos, hr_bd⟩ := Metric.continuous_iff.mp hgsq u₀ c hc_pos
  set r' := min (r / 2) (t₀ / 2); have hr'_pos : 0 < r' := lt_min (half_pos hr_pos) (half_pos ht₀)
  set α := max 0 (u₀ - r'); set β := min t₀ (u₀ + r')
  have hαβ : α < β := lt_min (max_lt ht₀ (by linarith [hu₀.2]))
    (max_lt (by linarith [hu₀.1]) (by linarith))
  have hge_c : ∀ u ∈ Set.Icc α β, c ≤ (g u) ^ 2 := fun u hu ↦ by
    have habs : |u - u₀| ≤ r' := abs_le.mpr
      ⟨by linarith [(le_max_right 0 (u₀ - r')).trans hu.1],
       by linarith [hu.2.trans (min_le_right t₀ (u₀ + r'))]⟩
    have hlt := hr_bd u ((Real.dist_eq u u₀).symm ▸
      habs.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos)))
    rw [Real.dist_eq] at hlt
    have hlo := (abs_lt.mp hlt).1; dsimp only [c] at hlo ⊢; linarith
  have hint_c : c * (β - α) ≤ ∫ u in α..β, (g u) ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hαβ.le
      (continuous_const.intervalIntegrable α β) (hgsq.intervalIntegrable α β) hge_c
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1
  have hmono : ∫ u in α..β, (g u) ^ 2 ≤ ∫ u in (0 : ℝ)..t₀, (g u) ^ 2 :=
    intervalIntegral.integral_mono_interval (le_max_left 0 (u₀ - r')) hαβ.le
      (min_le_left t₀ (u₀ + r')) (.of_forall fun u ↦ sq_nonneg (g u)) (hgsq.intervalIntegrable 0 t₀)
  linarith [mul_pos hc_pos (sub_pos.mpr hαβ)]

private lemma timeAug_first_coord_eq {d : ℕ} {p T : ℝ} (hp : 1 ≤ p)
    (X : TimeAugGeometricPRoughPath d hp 0 T) (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) :
    tensorPairing (timeExtend (dualEmpty (1 + d)))
      (roughSignature X.toGeometric ⟨0, Set.left_mem_Icc.mpr hT⟩ t) = t.1 := by
  rw [← integral_tensorPairing_timeAug_eq_timeExtend hp X (dualEmpty (1 + d)) hT t]
  simp_rw [tensorPairing_dualEmpty, roughSignature_zero_level]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- Linear signature functionals separate points of the stopped-path space $\Lambda_T$: if
$z_1, z_2 \in \Lambda_T$ have equal pairings $\langle l, S(z_i.1)_{0, T}\rangle$ for every dual
tensor $l \in T((\mathbb{R}^{1 + d})^*)$, then $z_1 = z_2$. -/
theorem lambda_eq_of_forall_tensorPairing_eq {d : ℕ} {p T : ℝ} {hp : 1 ≤ p}
    (hT : 0 ≤ T) {z₁ z₂ : LambdaRoughPath d hp T}
    (hpair : ∀ l : DualTensor (1 + d),
      tensorPairing l (roughSignature z₁.1.1 ⟨0, Set.left_mem_Icc.mpr hT⟩
        ⟨T, Set.right_mem_Icc.mpr hT⟩) =
      tensorPairing l (roughSignature z₂.1.1 ⟨0, Set.left_mem_Icc.mpr hT⟩
        ⟨T, Set.right_mem_Icc.mpr hT⟩)) :
    z₁ = z₂ := by
  let z_pt : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT⟩
  obtain ⟨X₁, hX₁⟩ := z₁.2; obtain ⟨X₂, hX₂⟩ := z₂.2
  set t₁ : Set.Icc (0 : ℝ) T := z₁.1.2; set t₂ : Set.Icc (0 : ℝ) T := z₂.1.2
  have hpair_X : ∀ l : DualTensor (1 + d),
      tensorPairing l (roughSignature X₁.toGeometric z_pt t₁) =
        tensorPairing l (roughSignature X₂.toGeometric z_pt t₂) := fun l ↦ by
    have h := hpair l
    rwa [hX₁, hX₂, roughSignature_freezeRoughPath X₁.toGeometric hT t₁,
      roughSignature_freezeRoughPath X₂.toGeometric hT t₂] at h
  have ht_eq : t₁ = t₂ := Subtype.ext <| by
    have h := hpair_X (timeExtend (dualEmpty (1 + d)))
    rwa [timeAug_first_coord_eq hp X₁ hT t₁, timeAug_first_coord_eq hp X₂ hT t₂] at h
  have hsig_le : ∀ u : Set.Icc (0 : ℝ) T, u ≤ t₁ →
      roughSignature X₁.toGeometric z_pt u = roughSignature X₂.toGeometric z_pt u :=
      fun u hut ↦ by
    rcases t₁.2.1.eq_or_lt with ht0 | ht_pos
    · rw [show u = z_pt from Subtype.ext (le_antisymm (hut.trans ht0.symm.le) u.2.1),
        roughSignature_diag, roughSignature_diag]
    · funext k w
      let l : DualTensor (1 + d) := dualWord k w
      let g : ℝ → ℝ := fun r ↦
        tensorPairing l (roughSignature X₁.toGeometric z_pt (Set.projIcc 0 T hT r)) -
          tensorPairing l (roughSignature X₂.toGeometric z_pt (Set.projIcc 0 T hT r))
      have hg_cont : Continuous g :=
        cont_sub (continuous_pairing_projIcc hp X₁ l hT) (continuous_pairing_projIcc hp X₂ l hT)
      have hmom : ∀ m : ℕ, ∫ r in (0 : ℝ)..t₁.1, (t₁.1 - r) ^ m * g r = 0 := fun m ↦ by
        have heq_rhs : tensorPairing ((timeExtend^[m + 1]) l)
              (roughSignature X₁.toGeometric z_pt t₁) =
            tensorPairing ((timeExtend^[m + 1]) l)
              (roughSignature X₂.toGeometric z_pt t₁) := by
          simpa only [← ht_eq] using hpair_X ((timeExtend^[m + 1]) l)
        have hc₁ : Continuous (fun r : ℝ ↦ ((t₁.1 - r) ^ m / (m.factorial : ℝ)) *
            tensorPairing l (roughSignature X₁.toGeometric z_pt (Set.projIcc 0 T hT r))) :=
          cont_mul (cont_div_const
            ((continuous_pow m).comp (cont_sub (continuous_const (y := t₁.1)) continuous_id))
            (m.factorial : ℝ)) (continuous_pairing_projIcc hp X₁ l hT)
        have hc₂ : Continuous (fun r : ℝ ↦ ((t₁.1 - r) ^ m / (m.factorial : ℝ)) *
            tensorPairing l (roughSignature X₂.toGeometric z_pt (Set.projIcc 0 T hT r))) :=
          cont_mul (cont_div_const
            ((continuous_pow m).comp (cont_sub (continuous_const (y := t₁.1)) continuous_id))
            (m.factorial : ℝ)) (continuous_pairing_projIcc hp X₂ l hT)
        have hdiff_div : ∫ r in (0 : ℝ)..t₁.1, ((t₁.1 - r) ^ m / (m.factorial : ℝ)) * g r = 0 := by
          have hcongr : (fun r : ℝ ↦ ((t₁.1 - r) ^ m / (m.factorial : ℝ)) * g r) =
              fun r ↦ ((t₁.1 - r) ^ m / (m.factorial : ℝ)) *
                  tensorPairing l (roughSignature X₁.toGeometric z_pt (Set.projIcc 0 T hT r)) -
                ((t₁.1 - r) ^ m / (m.factorial : ℝ)) *
                  tensorPairing l (roughSignature X₂.toGeometric z_pt (Set.projIcc 0 T hT r)) :=
            funext fun _ ↦ mul_sub _ _ _
          rw [hcongr, intervalIntegral.integral_sub (hc₁.intervalIntegrable 0 t₁.1)
            (hc₂.intervalIntegrable 0 t₁.1),
            integral_pow_mul_tensorPairing_timeAug hp X₁ l m hT t₁,
            integral_pow_mul_tensorPairing_timeAug hp X₂ l m hT t₁, heq_rhs, sub_self]
        have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hmul_eq : (fun r : ℝ ↦ (t₁.1 - r) ^ m * g r) =
            fun r ↦ (m.factorial : ℝ) * (((t₁.1 - r) ^ m / (m.factorial : ℝ)) * g r) :=
          funext fun _ ↦ by field_simp [hfac_ne]
        rw [hmul_eq, intervalIntegral.integral_const_mul, hdiff_div, mul_zero]
      have hgu := eq_zero_on_Icc_of_shifted_moments_zero ht_pos hg_cont hmom u.1 ⟨u.2.1, hut⟩
      dsimp only [g, l] at hgu
      rw [Set.projIcc_of_mem hT u.2, tensorPairing_dualWord, tensorPairing_dualWord] at hgu
      exact sub_eq_zero.mp hgu
  have hfreeze_eq : freezeRoughPath X₁.toGeometric t₁ = freezeRoughPath X₂.toGeometric t₂ := by
    rw [← ht_eq]; apply Subtype.ext; ext u v k w
    have hsolve : ∀ (Y : GeometricPRoughPath (1 + d) hp 0 T) (r s : Set.Icc (0 : ℝ) T),
        roughSignature Y r s =
          fullTensorMul (fullTensorInv (roughSignature Y z_pt r)) (roughSignature Y z_pt s) :=
        fun Y r s ↦ by
      have hmul := congrArg (fullTensorMul (fullTensorInv (roughSignature Y z_pt r)))
        (roughSignature_chen Y z_pt r s)
      rwa [← fullTensorMul_assoc, fullTensorInv_fullTensorMul (roughSignature_zero_level Y z_pt r),
        fullTensorOne_mul] at hmul
    have hsig_uv : roughSignature X₁.toGeometric (min u t₁) (min v t₁) =
        roughSignature X₂.toGeometric (min u t₁) (min v t₁) := by
      rw [hsolve X₁.toGeometric, hsolve X₂.toGeometric,
        hsig_le (min u t₁) (min_le_right u t₁), hsig_le (min v t₁) (min_le_right v t₁)]
    simpa only [fullTensorTrunc_roughSignature, freezeRoughPath_toFun] using
      congrArg (fun S ↦ fullTensorTrunc ⌊p⌋₊ S k w) hsig_uv
  exact Subtype.ext (Prod.ext (by rw [hX₁, hX₂, hfreeze_eq]) ht_eq)

/-- **Signature uniqueness for time-augmented geometric $p$-rough paths**: if
$\widehat{\mathbf{X}}_1, \widehat{\mathbf{X}}_2 \in \widehat{\Omega}^p([0, T], \mathbb{R}^d)$
have identical full signatures over $[0, T]$, then
$\widehat{\mathbf{X}}_1 = \widehat{\mathbf{X}}_2$. -/
theorem eq_of_roughSignature_eq_timeAug {d : ℕ} {p T : ℝ} {hp : 1 ≤ p}
    {X₁ X₂ : TimeAugGeometricPRoughPath d hp 0 T} (hT : 0 ≤ T)
    (hsig : roughSignature X₁.toGeometric ⟨0, Set.left_mem_Icc.mpr hT⟩
        ⟨T, Set.right_mem_Icc.mpr hT⟩ =
      roughSignature X₂.toGeometric ⟨0, Set.left_mem_Icc.mpr hT⟩
        ⟨T, Set.right_mem_Icc.mpr hT⟩) :
    X₁ = X₂ := by
  let T_pt : Set.Icc (0 : ℝ) T := ⟨T, Set.right_mem_Icc.mpr hT⟩
  have h1 : (restrictToLambda (X₁, T_pt)).1.1 = X₁.toGeometric := by
    rw [restrictToLambda_val]; exact freezeRoughPath_right X₁.toGeometric hT
  have h2 : (restrictToLambda (X₂, T_pt)).1.1 = X₂.toGeometric := by
    rw [restrictToLambda_val]; exact freezeRoughPath_right X₂.toGeometric hT
  have hz : restrictToLambda (X₁, T_pt) = restrictToLambda (X₂, T_pt) :=
    lambda_eq_of_forall_tensorPairing_eq hT fun l ↦ by rw [h1, h2, hsig]
  have hgeo : X₁.toGeometric = X₂.toGeometric := by
    have h := congrArg (fun z : LambdaRoughPath d hp T ↦ z.1.1) hz
    rwa [h1, h2] at h
  exact Subtype.ext (by
    simpa only [TimeAugGeometricPRoughPath.toGeometric_val] using
      congrArg (fun Y : GeometricPRoughPath (1 + d) hp 0 T ↦ Y.1) hgeo)

end IteratedTimeIntegralAndUniqueness

/-! ### Part 4: Compact-set Stone–Weierstrass signature density -/

section SignatureDensityOnCompacts

private noncomputable def lambdaSigContinuousMap {d : ℕ} {p T : ℝ} (hp : 1 ≤ p) (hT : 0 ≤ T)
    (l : DualTensor (1 + d)) : C(LambdaRoughPath d hp T, ℝ) where
  toFun z := tensorPairing l
    (roughSignature z.1.1 ⟨0, Set.left_mem_Icc.mpr hT⟩ ⟨T, Set.right_mem_Icc.mpr hT⟩)
  continuous_toFun :=
    (continuous_tensorPairing l).comp <| continuous_pi fun k ↦ continuous_pi fun w ↦
      (continuous_apply w).comp <|
        (continuous_roughSignature_level hp ⟨0, Set.left_mem_Icc.mpr hT⟩
          ⟨T, Set.right_mem_Icc.mpr hT⟩ k).comp (continuous_fst.comp continuous_subtype_val)

private lemma lambdaSigContinuousMap_apply {d : ℕ} {p T : ℝ} (hp : 1 ≤ p) (hT : 0 ≤ T)
    (l : DualTensor (1 + d)) (z : LambdaRoughPath d hp T) :
    lambdaSigContinuousMap hp hT l z = tensorPairing l
      (roughSignature z.1.1 ⟨0, Set.left_mem_Icc.mpr hT⟩ ⟨T, Set.right_mem_Icc.mpr hT⟩) := rfl

private noncomputable def lambdaSigSubalgebra {d : ℕ} {p T : ℝ} (hp : 1 ≤ p) (hT : 0 ≤ T) :
    Subalgebra ℝ C(LambdaRoughPath d hp T, ℝ) where
  carrier := Set.range (lambdaSigContinuousMap hp hT)
  mul_mem' := by
    rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
    exact ⟨shuffleMul l₁ l₂, ContinuousMap.ext fun z ↦
      (isGroupLike_iff_level_zero_and_shuffle.mp
        (isGroupLike_roughSignature hp z.1.1 ⟨0, Set.left_mem_Icc.mpr hT⟩
          ⟨T, Set.right_mem_Icc.mpr hT⟩)).2 l₁ l₂⟩
  one_mem' := ⟨dualEmpty (1 + d), ContinuousMap.ext fun z ↦ by
    change tensorPairing (dualEmpty (1 + d)) _ = 1
    rw [tensorPairing_dualEmpty, roughSignature_zero_level]⟩
  add_mem' := by
    rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
    exact ⟨l₁ + l₂, ContinuousMap.ext fun z ↦ tensorPairing_add_left l₁ l₂ _⟩
  zero_mem' := ⟨0, ContinuousMap.ext fun z ↦ by
    rw [lambdaSigContinuousMap_apply, ContinuousMap.zero_apply, tensorPairing_zero_left]⟩
  algebraMap_mem' r := ⟨r • dualEmpty (1 + d), ContinuousMap.ext fun z ↦ by
    change tensorPairing (r • dualEmpty (1 + d)) _ = r
    rw [tensorPairing_smul_left, tensorPairing_dualEmpty, roughSignature_zero_level, mul_one]⟩

/-- **Stone–Weierstrass density of linear signature functionals on high-probability compact sets**:
for every Borel probability measure $P$ on $\widehat{\Omega}^p([0, T], \mathbb{R}^d)$ and
$\varepsilon > 0$, there exists a compact set $K$ with $P(K) > 1 - \varepsilon$ such that every
continuous functional $\varphi \in C(\Lambda_T, \mathbb{R})$ can be uniformly approximated on
$K \times [0, T]$ within any $\eta > 0$ by a linear signature functional
$\langle l, S(\widehat{\mathbf{X}})_{0, t}\rangle$. -/
theorem exists_compact_tendstoUniformlyOn_signature {d : ℕ} {p T : ℝ} (hp : 1 ≤ p) (hT : 0 ≤ T)
    (P : Measure (TimeAugGeometricPRoughPath d hp 0 T)) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (TimeAugGeometricPRoughPath d hp 0 T),
      IsCompact K ∧ 1 - ε < P.real K ∧
      ∀ (φ : C(LambdaRoughPath d hp T, ℝ)) {η : ℝ}, 0 < η →
        ∃ l : DualTensor (1 + d), ∀ X ∈ K, ∀ t : Set.Icc (0 : ℝ) T,
          |φ (restrictToLambda (X, t)) -
            tensorPairing l (roughSignature X.toGeometric ⟨0, Set.left_mem_Icc.mpr hT⟩ t)| < η := by
  have htight : IsTightMeasureSet ({P} : Set (Measure (TimeAugGeometricPRoughPath d hp 0 T))) :=
    isTightMeasureSet_singleton
  obtain ⟨K, hK_comp, hK_compl⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
      (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  have hPK_compl_le : P.real Kᶜ ≤ ε / 2 :=
    ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hK_compl P (Set.mem_singleton P))
  have hPK_gt : 1 - ε < P.real K := by
    have hcompl : P.real Kᶜ = 1 - P.real K := by
      rw [measureReal_compl hK_comp.isClosed.measurableSet, probReal_univ]
    linarith [half_lt_self hε]
  refine ⟨K, hK_comp, hPK_gt, fun φ {η} hη ↦ ?_⟩
  have hsep : (lambdaSigSubalgebra (d := d) hp hT).SeparatesPoints := fun z₁ z₂ hne ↦ by
    by_contra h_all
    exact hne (lambda_eq_of_forall_tensorPairing_eq hT fun l ↦ not_ne_iff.mp fun hne_l ↦
      h_all ⟨lambdaSigContinuousMap hp hT l,
        ⟨lambdaSigContinuousMap hp hT l, Subalgebra.mem_carrier.mp ⟨l, rfl⟩, rfl⟩, hne_l⟩)
  have hKΛ : IsCompact (restrictToLambda '' (K ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) T)))) :=
    (hK_comp.prod isCompact_univ).image continuous_restrictToLambda
  obtain ⟨g, hgA, hg_approx⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep φ hKΛ hη
  obtain ⟨l, rfl⟩ : ∃ l, lambdaSigContinuousMap hp hT l = g := Subalgebra.mem_carrier.mpr hgA
  refine ⟨l, fun X hX t ↦ ?_⟩
  have hlt := hg_approx (restrictToLambda (X, t)) ⟨(X, t), ⟨hX, Set.mem_univ t⟩, rfl⟩
  rw [Real.norm_eq_abs, abs_sub_comm, lambdaSigContinuousMap_apply, restrictToLambda_val,
    roughSignature_freezeRoughPath X.toGeometric hT t] at hlt
  exact hlt

end SignatureDensityOnCompacts

end ProbabilityTheory
