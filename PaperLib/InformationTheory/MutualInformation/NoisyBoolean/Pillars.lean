module

public import PaperLib.InformationTheory.MutualInformation.NoisyBoolean.NearDictator

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Samorodnitsky's Near-Dictatorship Mutual-Information Bound

This file proves monotonicity of the logarithmic defect moduli $t \mapsto t \ln(1 / t)$ and
$t \mapsto t \sqrt{\ln(1 / t)}$ on $[0, e^{-1}]$, Samorodnitsky's near-dictatorship
mutual-information theorem (Samorodnitsky, *IEEE Trans. Inform. Theory* 62(10), 5446–5464, 2016)
via codimension-one slice decomposition, Chang–Talagrand level-$1$ defect control, chi-square
divergence, and a pointwise single-bit BSC data-processing deficit bound, together with sign-free,
multiplicative-defect, and $\{0, 1\}$-indicator corollaries, zero-tail base cases, and
hypothesis-sharpness counterexamples.

## Main results

- `PaperLib.BooleanFunction.mul_log_inv_mono`,
  `PaperLib.BooleanFunction.mul_sqrt_log_inv_mono`: monotonicity of
  $t \mapsto t \ln(1 / t)$ and $t \mapsto t \sqrt{\ln(1 / t)}$ on $[0, e^{-1}]$.
- `PaperLib.BooleanFunction.samorodnitsky_near_dictator_noisyMutualInfo_le_bscCapacity`:
  Samorodnitsky's near-dictatorship mutual-information bound.
- `PaperLib.BooleanFunction.samorodnitsky_near_dictator_abs_noisyMutualInfo_le_bscCapacity`,
  `PaperLib.BooleanFunction.samorodnitsky_near_dictator_defect_params_le_bscCapacity`,
  `PaperLib.BooleanFunction.samorodnitsky_near_dictator_indicator_le_bscCapacity`: sign-free,
  multiplicative-defect $(\alpha_{\mathrm{def}}, \beta)$, and $\{0, 1\}$-indicator corollaries.
- `PaperLib.BooleanFunction.noisyMutualInfo_le_bscCapacity_of_highDegFourierWeight_eq_zero`,
  `PaperLib.BooleanFunction.exists_highDegFourierWeight_eq_zero_and_dictator_defect_zero`,
  `PaperLib.BooleanFunction.exists_boolValued_far_from_dictator_defect_gt_inv_exp_one`,
  `PaperLib.BooleanFunction.exists_not_isBoolValued_highDegFourierWeight_zero_gt_bscCapacity`:
  unconditional base-case and hypothesis-sharpness results.

## References

- A. Samorodnitsky, *On the Entropy of a Noisy Function*, IEEE Transactions on Information Theory
  62(10) (2016), 5446–5464 (`DOI:10.1109/tit.2016.2584625`).
- G. R. Kumar and T. A. Courtade, *Which Boolean Functions are Most Informative?*, IEEE
  Transactions on Information Theory 60(6) (2014), 3399–3407.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014).
-/

public section
noncomputable section

open BooleanFunction
open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_eq_one_or_neg_one)

namespace PaperLib.BooleanFunction

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Monotonicity of Logarithmic Defect Moduli on `[0, e⁻¹]` -/

section LogModuli

private lemma one_le_log_inv_local {x : ℝ} (hx0 : 0 < x) (hx : x ≤ (Real.exp 1)⁻¹) :
    1 ≤ Real.log (1 / x) := by
  have hexp : Real.exp 1 ≤ 1 / x := (le_div_iff₀ hx0).mpr (by
    have hpos := Real.exp_pos 1
    have hmul := mul_le_mul_of_nonneg_left hx hpos.le
    rwa [mul_inv_cancel₀ hpos.ne'] at hmul)
  simpa using Real.log_le_log (Real.exp_pos 1) hexp

private lemma monotoneOn_of_hasDerivAt_nonneg_local {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ D, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hnn x (interior_subset hx))

/-- Monotonicity of $t \mapsto t \ln(1 / t)$ on $[0, e^{-1}]$ (with $0 \ln(1 / 0) = 0$). -/
theorem mul_log_inv_mono {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ (Real.exp 1)⁻¹) :
    u * Real.log (1 / u) ≤ v * Real.log (1 / v) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp only [zero_mul]
    rcases eq_or_lt_of_le huv with rfl | hv_pos
    · simp
    · exact mul_nonneg hv_pos.le (by linarith [one_le_log_inv_local hv_pos hv])
  · let f : ℝ → ℝ := fun t ↦ -t * Real.log t
    have hf_eq : ∀ {t : ℝ}, t * Real.log (1 / t) = f t := fun {t} ↦ by
      dsimp [f]; rw [one_div, Real.log_inv]; ring
    rw [hf_eq, hf_eq]
    refine monotoneOn_of_hasDerivAt_nonneg_local (convex_Icc u v)
      (f' := fun t ↦ Real.log (1 / t) - 1) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    · have ht_pos : 0 < t := hu_pos.trans_le ht.1
      exact (((hasDerivAt_id t).fun_neg).fun_mul (Real.hasDerivAt_log ht_pos.ne')).congr_deriv
        (by dsimp only [id]; rw [one_div, Real.log_inv]; field_simp [ht_pos.ne']; ring)
    · have ht_pos : 0 < t := hu_pos.trans_le ht.1
      linarith [one_le_log_inv_local ht_pos (ht.2.trans hv)]

/-- Monotonicity of $t \mapsto t \sqrt{\ln(1 / t)}$ on $[0, e^{-1}]$ (with $0 \ln(1 / 0) = 0$). -/
theorem mul_sqrt_log_inv_mono {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ (Real.exp 1)⁻¹) :
    u * Real.sqrt (Real.log (1 / u)) ≤ v * Real.sqrt (Real.log (1 / v)) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp only [zero_mul]
    exact mul_nonneg (hu0.trans huv) (Real.sqrt_nonneg _)
  · have hsq : u ^ 2 * Real.log (1 / u) ≤ v ^ 2 * Real.log (1 / v) := by
      let g : ℝ → ℝ := fun t ↦ -t ^ 2 * Real.log t
      have hg_eq : ∀ {t : ℝ}, t ^ 2 * Real.log (1 / t) = g t := fun {t} ↦ by
        dsimp [g]; rw [one_div, Real.log_inv]; ring
      rw [hg_eq, hg_eq]
      refine monotoneOn_of_hasDerivAt_nonneg_local (convex_Icc u v)
        (f' := fun t ↦ t * (2 * Real.log (1 / t) - 1)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
      · have ht_pos : 0 < t := hu_pos.trans_le ht.1
        exact (((hasDerivAt_pow 2 t).fun_neg).fun_mul (Real.hasDerivAt_log ht_pos.ne')).congr_deriv
          (by rw [one_div, Real.log_inv]; field_simp [ht_pos.ne']; ring)
      · have ht_pos : 0 < t := hu_pos.trans_le ht.1
        exact mul_nonneg ht_pos.le (by linarith [one_le_log_inv_local ht_pos (ht.2.trans hv)])
    have hv0 : 0 ≤ v := hu0.trans huv
    calc u * Real.sqrt (Real.log (1 / u))
        = Real.sqrt (u ^ 2 * Real.log (1 / u)) := by
          rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu0]
      _ ≤ Real.sqrt (v ^ 2 * Real.log (1 / v)) := Real.sqrt_le_sqrt hsq
      _ = v * Real.sqrt (Real.log (1 / v)) := by
          rw [Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv0]

end LogModuli

/-! ### Symmetric Binary Information Potential and Pointwise Analytic Bounds -/

section InfoPotential

private def symInfoPot (t : ℝ) : ℝ :=
  -(Real.negMulLog (1 + t) + Real.negMulLog (1 - t))

private lemma symInfoPot_eq (t : ℝ) :
    symInfoPot t = -(Real.negMulLog (1 + t) + Real.negMulLog (1 - t)) := rfl

private lemma symInfoPot_neg (t : ℝ) : symInfoPot (-t) = symInfoPot t := by
  simp only [symInfoPot_eq]
  rw [show 1 + -t = 1 - t by ring, show 1 - -t = 1 + t by ring, add_comm]

private lemma symInfoPot_zero : symInfoPot 0 = 0 := by
  simp [symInfoPot_eq]

private lemma symInfoPot_eq_two_mul_log_two_mul {t : ℝ} (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    symInfoPot t = 2 * Real.log 2 * (1 - binaryEntropyBits ((1 + t) / 2)) := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h1p : 0 ≤ 1 + t := by linarith
  have h1m : 0 ≤ 1 - t := by linarith
  have hml1 : Real.negMulLog ((1 + t) / 2) =
      Real.negMulLog (1 + t) / 2 + ((1 + t) / 2) * Real.log 2 := by
    rcases eq_or_lt_of_le h1p with hp0 | hp_pos
    · rw [← hp0]; simp
    · simp only [Real.negMulLog]
      rw [Real.log_div hp_pos.ne' two_ne_zero]
      ring
  have hml2 : Real.negMulLog ((1 - t) / 2) =
      Real.negMulLog (1 - t) / 2 + ((1 - t) / 2) * Real.log 2 := by
    rcases eq_or_lt_of_le h1m with hm0 | hm_pos
    · rw [← hm0]; simp
    · simp only [Real.negMulLog]
      rw [Real.log_div hm_pos.ne' two_ne_zero]
      ring
  rw [symInfoPot_eq, binaryEntropyBits_eq_negMulLog_add,
    show 1 - (1 + t) / 2 = (1 - t) / 2 by ring, hml1, hml2]
  field_simp [hlog2_ne]
  ring

private lemma sq_le_symInfoPot {r : ℝ} (hr : |r| ≤ 1) : r ^ 2 ≤ symInfoPot r := by
  have hr_abs := abs_le.mp hr
  set α : ℝ := (1 - r) / 2
  have hα0 : 0 ≤ α := by dsimp [α]; linarith
  have hα1 : α ≤ 1 := by dsimp [α]; linarith
  have hcap := bscCapacity_ge_sq_div_two_log_two hα0 hα1
  have h1m2 : 1 - 2 * α = r := by dsimp [α]; ring
  have h1p2 : (1 + r) / 2 = 1 - α := by dsimp [α]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [h1m2, bscCapacity_def, ← binaryEntropyBits_one_sub α, ← h1p2] at hcap
  rw [symInfoPot_eq_two_mul_log_two_mul hr_abs.1 hr_abs.2]
  exact (div_le_iff₀ (by positivity)).mp hcap |>.trans_eq (by ring)

private lemma negMulLog_chi_sq_le {u w : ℝ} (hu : 0 ≤ u) (hw : 0 < w) :
    (-Real.negMulLog u) - (-Real.negMulLog w) - (Real.log w + 1) * (u - w) ≤
      (u - w) ^ 2 / w := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [Real.negMulLog, Real.log_zero, mul_zero, neg_zero, zero_sub, sub_neg_eq_add]
    field_simp [hw.ne']
    ring_nf
    exact le_rfl
  · simp only [Real.negMulLog]
    have hlog : Real.log (u / w) ≤ u / w - 1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hw)
    rw [Real.log_div hu_pos.ne' hw.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    rw [show u * (u / w - 1) = (u - w) ^ 2 / w + (u - w) by field_simp [hw.ne']; ring] at hmul
    linarith

private lemma symInfoPot_chi_sq_le {μ v : ℝ} (hμ : |μ| < 1) (hv : |v| ≤ 1) :
    symInfoPot v - symInfoPot μ - (Real.log (1 + μ) - Real.log (1 - μ)) * (v - μ) ≤
      2 * (v - μ) ^ 2 / (1 - μ ^ 2) := by
  have hμ_abs := abs_lt.mp hμ
  have hv_abs := abs_le.mp hv
  have h1pm : 0 < 1 + μ := by linarith
  have h1mm : 0 < 1 - μ := by linarith
  have h1pv : 0 ≤ 1 + v := by linarith
  have h1mv : 0 ≤ 1 - v := by linarith
  have h1 := negMulLog_chi_sq_le h1pv h1pm
  have h2 := negMulLog_chi_sq_le h1mv h1mm
  have hsum := add_le_add h1 h2
  have h_lhs :
      (-Real.negMulLog (1 + v) - -Real.negMulLog (1 + μ) -
        (Real.log (1 + μ) + 1) * (1 + v - (1 + μ))) +
      (-Real.negMulLog (1 - v) - -Real.negMulLog (1 - μ) -
        (Real.log (1 - μ) + 1) * (1 - v - (1 - μ))) =
      symInfoPot v - symInfoPot μ - (Real.log (1 + μ) - Real.log (1 - μ)) * (v - μ) := by
    simp only [symInfoPot_eq]; ring
  have h_rhs :
      (1 + v - (1 + μ)) ^ 2 / (1 + μ) + (1 - v - (1 - μ)) ^ 2 / (1 - μ) =
      2 * (v - μ) ^ 2 / (1 - μ ^ 2) := by
    have h1m2 : 1 - μ ^ 2 = (1 + μ) * (1 - μ) := by ring
    rw [div_add_div _ _ h1pm.ne' h1mm.ne', ← h1m2]
    congr 1
    ring
  linarith only [hsum, h_lhs, h_rhs]

private lemma hasDerivAt_symInfoPot {t : ℝ} (ht : |t| < 1) :
    HasDerivAt symInfoPot (Real.log (1 + t) - Real.log (1 - t)) t := by
  have ht_abs := abs_lt.mp ht
  have h1p : 1 + t ≠ 0 := by linarith
  have h1m : 1 - t ≠ 0 := by linarith
  have hd1 := (Real.hasDerivAt_negMulLog h1p).comp t ((hasDerivAt_id t).const_add 1)
  have hd2 := (Real.hasDerivAt_negMulLog h1m).comp t ((hasDerivAt_id t).const_sub 1)
  exact (hd1.add hd2).neg.congr_deriv (by ring)

private lemma hasDerivAt_symInfoPot_deriv {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun x ↦ Real.log (1 + x) - Real.log (1 - x)) (2 / (1 - t ^ 2)) t := by
  have ht_abs := abs_lt.mp ht
  have h1p : 1 + t ≠ 0 := by linarith
  have h1m : 1 - t ≠ 0 := by linarith
  have hd1 := ((hasDerivAt_id t).const_add 1).log h1p
  have hd2 := ((hasDerivAt_id t).const_sub 1).log h1m
  refine (hd1.sub hd2).congr_deriv ?_
  dsimp only [id]
  have h1t2 : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
  rw [div_sub_div _ _ h1p h1m, ← h1t2]
  congr 1
  ring

private lemma symInfoPot_pair_sub_le_of_lt {q p r : ℝ} (hqp : |q| + |p| ≤ 1)
    (hq : |q| < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (symInfoPot (q + r * p) + symInfoPot (q - r * p)) / 2 - symInfoPot q ≤
      (p ^ 2 / (1 - q ^ 2)) * symInfoPot r := by
  have hq2_pos : 0 < 1 - q ^ 2 := sub_pos.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg q])
  let G : ℝ → ℝ := fun t ↦
    (p ^ 2 / (1 - q ^ 2)) * symInfoPot t -
      ((symInfoPot (q + t * p) + symInfoPot (q - t * p)) / 2 - symInfoPot q)
  let G' : ℝ → ℝ := fun t ↦
    (p ^ 2 / (1 - q ^ 2)) * (Real.log (1 + t) - Real.log (1 - t)) -
      (p / 2) * ((Real.log (1 + (q + t * p)) - Real.log (1 - (q + t * p))) -
        (Real.log (1 + (q - t * p)) - Real.log (1 - (q - t * p))))
  let G'' : ℝ → ℝ := fun t ↦
    (p ^ 2 / (1 - q ^ 2)) * (2 / (1 - t ^ 2)) -
      p ^ 2 * (1 / (1 - (q + t * p) ^ 2) + 1 / (1 - (q - t * p) ^ 2))
  have hbounds : ∀ t ∈ Set.Icc 0 r, |t| < 1 ∧ |q + t * p| < 1 ∧ |q - t * p| < 1 := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := ht.2.trans_lt hr1
    have htp : |t * p| < 1 - |q| := by
      rw [abs_mul, abs_of_nonneg ht0]
      rcases eq_or_lt_of_le (abs_nonneg p) with hp0 | hp_pos
      · rw [← hp0, mul_zero]; linarith [abs_lt.mp hq]
      · exact (mul_lt_mul_of_pos_right ht1 hp_pos).trans_le (by linarith)
    refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · exact (abs_add_le q (t * p)).trans_lt (by linarith)
    · exact (abs_sub q (t * p)).trans_lt (by linarith)
  have hG'_nn : ∀ t ∈ Set.Icc 0 r, 0 ≤ G' t := by
    have hmono' : MonotoneOn G' (Set.Icc 0 r) := by
      refine monotoneOn_of_hasDerivAt_nonneg_local (convex_Icc 0 r) (f' := G'')
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · obtain ⟨ht_lt, hqp_lt, hqm_lt⟩ := hbounds t ht
        have hd0 := (hasDerivAt_symInfoPot_deriv ht_lt).const_mul (p ^ 2 / (1 - q ^ 2))
        have hd_p := (hasDerivAt_symInfoPot_deriv hqp_lt).comp t
          (((hasDerivAt_id t).mul_const p).const_add q)
        have hd_m := (hasDerivAt_symInfoPot_deriv hqm_lt).comp t
          ((hasDerivAt_const t q).sub ((hasDerivAt_id t).mul_const p))
        exact (hd0.sub ((hd_p.sub hd_m).const_mul (p / 2))).congr_deriv
          (by dsimp only [id, G'']; ring)
      · obtain ⟨ht_lt, hqp_lt, hqm_lt⟩ := hbounds t ht
        have h1t_pos : 0 < 1 - t ^ 2 := sub_pos.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg t])
        have h1qp_pos : 0 < 1 - (q + t * p) ^ 2 :=
          sub_pos.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg (q + t * p)])
        have h1qm_pos : 0 < 1 - (q - t * p) ^ 2 :=
          sub_pos.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg (q - t * p)])
        set a : ℝ := |q|
        set b : ℝ := t ^ 2
        set d : ℝ := (1 - a) ^ 2 - p ^ 2
        have ha0 : 0 ≤ a := abs_nonneg q
        have ha_sq : a ^ 2 = q ^ 2 := sq_abs q
        have h1ma_nn : 0 ≤ 1 - a := by linarith only [hq]
        have hb0 : 0 ≤ b := sq_nonneg t
        have h1mb_nn : 0 ≤ 1 - b := by
          dsimp [b]; rw [← sq_abs]; nlinarith [abs_nonneg t, (abs_lt.mp ht_lt).2]
        have hd0 : 0 ≤ d := by
          dsimp [d]
          have hp_le : |p| ≤ 1 - a := by dsimp [a]; linarith
          rw [← sq_abs p]
          nlinarith only [hp_le, abs_nonneg p]
        have hpoly :
            p ^ 4 * t ^ 2 + p ^ 2 * q ^ 2 * t ^ 2 - 3 * p ^ 2 * q ^ 2 - p ^ 2 * t ^ 2 - p ^ 2 +
                q ^ 4 - 2 * q ^ 2 + 1 =
              2 * a * (1 - a) ^ 3 * (1 - b) + b * d ^ 2 +
                d * ((1 - b) * (1 + 3 * a ^ 2) + 4 * a * b) := by
          dsimp [b, d]
          have hq4 : q ^ 4 = a ^ 4 := by
            rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, ← ha_sq]; ring
          rw [hq4, ← ha_sq]
          ring
        have hnum_nn : 0 ≤
            p ^ 4 * t ^ 2 + p ^ 2 * q ^ 2 * t ^ 2 - 3 * p ^ 2 * q ^ 2 - p ^ 2 * t ^ 2 - p ^ 2 +
              q ^ 4 - 2 * q ^ 2 + 1 := by
          rw [hpoly]
          have h1 : 0 ≤ 2 * a * (1 - a) ^ 3 * (1 - b) :=
            mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h1ma_nn 3)) h1mb_nn
          have h2 : 0 ≤ b * d ^ 2 := mul_nonneg hb0 (sq_nonneg d)
          have h3 : 0 ≤ d * ((1 - b) * (1 + 3 * a ^ 2) + 4 * a * b) :=
            mul_nonneg hd0 (add_nonneg (mul_nonneg h1mb_nn (by positivity))
              (mul_nonneg (mul_nonneg (by norm_num) ha0) hb0))
          linarith only [h1, h2, h3]
        have hG''_eq : G'' t =
            2 * p ^ 2 * t ^ 2 * (p ^ 4 * t ^ 2 + p ^ 2 * q ^ 2 * t ^ 2 - 3 * p ^ 2 * q ^ 2 -
              p ^ 2 * t ^ 2 - p ^ 2 + q ^ 4 - 2 * q ^ 2 + 1) /
              ((1 - q ^ 2) * (1 - t ^ 2) * (1 - (q + t * p) ^ 2) * (1 - (q - t * p) ^ 2)) := by
          dsimp [G'']
          have h1q : 1 - q ^ 2 ≠ 0 := hq2_pos.ne'
          have h1t : 1 - t ^ 2 ≠ 0 := h1t_pos.ne'
          have h1p : 1 - (q + t * p) ^ 2 ≠ 0 := h1qp_pos.ne'
          have h1m : 1 - (q - t * p) ^ 2 ≠ 0 := h1qm_pos.ne'
          rw [div_mul_div_comm, div_add_div _ _ h1p h1m, ← mul_div_assoc,
            div_sub_div _ _ (mul_ne_zero h1q h1t) (mul_ne_zero h1p h1m)]
          congr 1 <;> ring
        rw [hG''_eq]
        exact div_nonneg (mul_nonneg (by positivity) hnum_nn) (by positivity)
    intro t ht
    have hG'0 : G' 0 = 0 := by dsimp [G']; simp
    exact hG'0 ▸ hmono' ⟨le_rfl, hr0⟩ ht ht.1
  have hmono : MonotoneOn G (Set.Icc 0 r) := by
    refine monotoneOn_of_hasDerivAt_nonneg_local (convex_Icc 0 r) (f' := G')
      (fun t ht ↦ ?_) hG'_nn
    obtain ⟨ht_lt, hqp_lt, hqm_lt⟩ := hbounds t ht
    have hd0 := (hasDerivAt_symInfoPot ht_lt).const_mul (p ^ 2 / (1 - q ^ 2))
    have hd_p := (hasDerivAt_symInfoPot hqp_lt).comp t (((hasDerivAt_id t).mul_const p).const_add q)
    have hd_m := (hasDerivAt_symInfoPot hqm_lt).comp t
      ((hasDerivAt_const t q).sub ((hasDerivAt_id t).mul_const p))
    exact (hd0.sub
      (((hd_p.add hd_m).div_const 2).sub (hasDerivAt_const t (symInfoPot q)))).congr_deriv
      (by dsimp only [id, G']; ring)
  have hG0 : G 0 = 0 := by dsimp [G]; simp [symInfoPot_zero]
  have hGr : 0 ≤ G r := hG0 ▸ hmono ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
  dsimp [G] at hGr
  linarith

private lemma sq_mul_one_sub_le_symInfoPot_deficit {q p r : ℝ} (hqp : |q| + |p| ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r ^ 2 * (1 - p ^ 2 - q ^ 2) ≤
      symInfoPot r + symInfoPot q - (symInfoPot (q + r * p) + symInfoPot (q - r * p)) / 2 := by
  have h1pq_nn : 0 ≤ 1 - p ^ 2 - q ^ 2 := by
    have hsq : p ^ 2 + q ^ 2 ≤ (|q| + |p|) ^ 2 := by
      rw [← sq_abs q, ← sq_abs p]
      nlinarith [abs_nonneg q, abs_nonneg p]
    have hab1 : (|q| + |p|) ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg q, abs_nonneg p]
    linarith
  have hΦr : r ^ 2 ≤ symInfoPot r := sq_le_symInfoPot (abs_le.mpr ⟨by linarith, hr1.le⟩)
  have hq_le1 : |q| ≤ 1 := by linarith [abs_nonneg p]
  rcases eq_or_lt_of_le hq_le1 with hq_eq1 | hq_lt1
  · have hp0 : p = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg p))
    have hq2 : q ^ 2 = 1 := by rw [← sq_abs, hq_eq1]; norm_num
    rw [hp0, zero_pow two_ne_zero, mul_zero, add_zero, sub_zero, hq2]
    ring_nf
    linarith [sq_nonneg r]
  · have hpair := symInfoPot_pair_sub_le_of_lt hqp hq_lt1 hr0 hr1
    have h1q2_pos : 0 < 1 - q ^ 2 := sub_pos.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg q])
    have h1q2_le1 : 1 - q ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg q)
    have hcoef : 1 - p ^ 2 - q ^ 2 ≤ 1 - p ^ 2 / (1 - q ^ 2) := by
      rw [show 1 - p ^ 2 / (1 - q ^ 2) = (1 - p ^ 2 - q ^ 2) / (1 - q ^ 2) by
        field_simp [h1q2_pos.ne']; ring]
      exact le_div_self h1pq_nn h1q2_pos h1q2_le1
    calc r ^ 2 * (1 - p ^ 2 - q ^ 2)
        ≤ symInfoPot r * (1 - p ^ 2 - q ^ 2) := mul_le_mul_of_nonneg_right hΦr h1pq_nn
      _ ≤ symInfoPot r * (1 - p ^ 2 / (1 - q ^ 2)) :=
          mul_le_mul_of_nonneg_left hcoef (by linarith [sq_nonneg r])
      _ = symInfoPot r - (p ^ 2 / (1 - q ^ 2)) * symInfoPot r := by ring
      _ ≤ symInfoPot r + symInfoPot q - (symInfoPot (q + r * p) + symInfoPot (q - r * p)) / 2 := by
          linarith

end InfoPotential

/-! ### Codimension-One Slice Decomposition and Near-Dictator Estimate -/

section NearDictatorProof

private lemma fourierCoeff_sliceAvg {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι)
    (b : Ω[ι] → ℝ) (S' : Finset {j : ι // j ≠ k}) :
    fourierCoeff (fun y : Ω[{j : ι // j ≠ k}] ↦
      (b (sliceBool k false y) + b (sliceBool k true y)) / 2) S' =
        fourierCoeff b (S'.map ⟨Subtype.val, Subtype.coe_injective⟩) := by
  let emb : {j : ι // j ≠ k} ↪ ι := ⟨Subtype.val, Subtype.coe_injective⟩
  let S : Finset ι := S'.map emb
  have hchar : ∀ (c : Bool) (y : Ω[{j : ι // j ≠ k}]),
      walshChar S (sliceBool k c y) = walshChar S' y := fun c y ↦ by
    rw [walshChar_def, walshChar_def, Finset.prod_map]
    exact Finset.prod_congr rfl fun j _ ↦ by dsimp [emb]; rw [sliceBool_of_ne k c y j.2]
  rw [fourierCoeff_def, cubeInner_def, fourierCoeff_def, cubeInner_def,
    cubeExpect_eq_avg_sliceBool k (fun x ↦ b x * walshChar S x)]
  simp_rw [hchar]
  rw [show (fun y : Ω[{j : ι // j ≠ k}] ↦
      (b (sliceBool k false y) + b (sliceBool k true y)) / 2 * walshChar S' y) =
    fun y ↦ (1 / 2 : ℝ) * (b (sliceBool k false y) * walshChar S' y +
      b (sliceBool k true y) * walshChar S' y) from funext fun _ ↦ by ring,
    cubeExpect_smul, cubeExpect_add]
  ring

private lemma fourierCoeff_sliceDiff {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι)
    (b : Ω[ι] → ℝ) (S' : Finset {j : ι // j ≠ k}) :
    fourierCoeff (fun y : Ω[{j : ι // j ≠ k}] ↦
      (b (sliceBool k false y) - b (sliceBool k true y)) / 2) S' =
        fourierCoeff b (insert k (S'.map ⟨Subtype.val, Subtype.coe_injective⟩)) := by
  let emb : {j : ι // j ≠ k} ↪ ι := ⟨Subtype.val, Subtype.coe_injective⟩
  let S : Finset ι := S'.map emb
  have hkS : k ∉ S := by
    simp only [S, Finset.mem_map, not_exists, not_and]
    exact fun j _ hj ↦ j.2 hj
  have hchar_map : ∀ (c : Bool) (y : Ω[{j : ι // j ≠ k}]),
      walshChar S (sliceBool k c y) = walshChar S' y := fun c y ↦ by
    rw [walshChar_def, walshChar_def, Finset.prod_map]
    exact Finset.prod_congr rfl fun j _ ↦ by dsimp [emb]; rw [sliceBool_of_ne k c y j.2]
  have hchar_false : ∀ y : Ω[{j : ι // j ≠ k}],
      walshChar (insert k S) (sliceBool k false y) = walshChar S' y := fun y ↦ by
    rw [walshChar_insert hkS, sliceBool_same, boolSign_false, one_mul, hchar_map false y]
  have hchar_true : ∀ y : Ω[{j : ι // j ≠ k}],
      walshChar (insert k S) (sliceBool k true y) = -walshChar S' y := fun y ↦ by
    rw [walshChar_insert hkS, sliceBool_same, boolSign_true, neg_one_mul, hchar_map true y]
  rw [fourierCoeff_def, cubeInner_def, fourierCoeff_def, cubeInner_def,
    cubeExpect_eq_avg_sliceBool k (fun x ↦ b x * walshChar (insert k S) x)]
  simp_rw [hchar_false, hchar_true]
  rw [show (fun y : Ω[{j : ι // j ≠ k}] ↦
      (b (sliceBool k false y) - b (sliceBool k true y)) / 2 * walshChar S' y) =
    fun y ↦ (1 / 2 : ℝ) * (b (sliceBool k false y) * walshChar S' y +
      b (sliceBool k true y) * -walshChar S' y) from funext fun _ ↦ by ring,
    cubeExpect_smul, cubeExpect_add]
  ring

private lemma highDegFourierWeight_eq_slice {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι)
    (b : Ω[ι] → ℝ) :
    highDegFourierWeight b =
      highDegFourierWeight (fun y : Ω[{j : ι // j ≠ k}] ↦
        (b (sliceBool k false y) + b (sliceBool k true y)) / 2) +
      cubeVar (fun y : Ω[{j : ι // j ≠ k}] ↦
        (b (sliceBool k false y) - b (sliceBool k true y)) / 2) := by
  let emb : {j : ι // j ≠ k} ↪ ι := ⟨Subtype.val, Subtype.coe_injective⟩
  have hpart :
      highDegFourierWeight b =
        (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card ∧ k ∉ S),
          fourierCoeff b S ^ 2) +
        (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card ∧ k ∈ S),
          fourierCoeff b S ^ 2) := by
    rw [highDegFourierWeight_def,
      ← Finset.sum_filter_add_sum_filter_not _ (fun S : Finset ι ↦ k ∉ S)]
    congr 1 <;> refine Finset.sum_congr (by ext S; simp [and_comm]) fun _ _ ↦ rfl
  have h1 :
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card ∧ k ∉ S), fourierCoeff b S ^ 2 =
        highDegFourierWeight (fun y : Ω[{j : ι // j ≠ k}] ↦
          (b (sliceBool k false y) + b (sliceBool k true y)) / 2) := by
    rw [highDegFourierWeight_def, eq_comm]
    refine Finset.sum_bij (fun S' _ ↦ S'.map emb)
      (fun S' hS' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa only [Finset.card_map] using (Finset.mem_filter.mp hS').2,
        fun hk ↦ by
          obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hk
          exact j.2 hj⟩)
      (fun S₁ _ S₂ _ h ↦ Finset.map_injective emb h)
      (fun S hS ↦ ?_)
      (fun S' _ ↦ by rw [fourierCoeff_sliceAvg])
    have hk_not : k ∉ S := (Finset.mem_filter.mp hS).2.2
    let S' : Finset {j : ι // j ≠ k} :=
      S.preimage emb (fun x _ y _ hxy ↦ Subtype.coe_injective hxy)
    have hmap : S'.map emb = S := by
      ext x; rw [Finset.mem_map]
      refine ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ Finset.mem_preimage.mp hj, fun hx ↦
        ⟨⟨x, fun hxk ↦ hk_not (hxk ▸ hx)⟩, Finset.mem_preimage.mpr hx, rfl⟩⟩
    refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmap⟩
    rw [← Finset.card_map emb, hmap]
    exact (Finset.mem_filter.mp hS).2.1
  have h2 :
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card ∧ k ∈ S), fourierCoeff b S ^ 2 =
        cubeVar (fun y : Ω[{j : ι // j ≠ k}] ↦
          (b (sliceBool k false y) - b (sliceBool k true y)) / 2) := by
    rw [cubeVar_eq_sum_fourierCoeff_sq, eq_comm]
    refine Finset.sum_bij (fun S' _ ↦ insert k (S'.map emb))
      (fun S' hS' ↦ by
        have hne : S'.Nonempty := (Finset.mem_filter.mp hS').2
        have hk_not : k ∉ S'.map emb := fun hk ↦ by
          obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hk
          exact j.2 hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self k _⟩
        rw [Finset.card_insert_of_notMem hk_not, Finset.card_map]
        exact Nat.succ_lt_succ hne.card_pos)
      (fun S₁ _ S₂ _ h ↦ by
        have hk1 : k ∉ S₁.map emb := fun hk ↦ by
          obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hk; exact j.2 hj
        have hk2 : k ∉ S₂.map emb := fun hk ↦ by
          obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hk; exact j.2 hj
        have he := congr_arg (fun T : Finset ι ↦ T.erase k) h
        rw [Finset.erase_insert hk1, Finset.erase_insert hk2] at he
        exact Finset.map_injective emb he)
      (fun S hS ↦ ?_)
      (fun S' _ ↦ by rw [fourierCoeff_sliceDiff])
    have hk_mem : k ∈ S := (Finset.mem_filter.mp hS).2.2
    let S' : Finset {j : ι // j ≠ k} :=
      (S.erase k).preimage emb (fun x _ y _ hxy ↦ Subtype.coe_injective hxy)
    have hmap : S'.map emb = S.erase k := by
      ext x; rw [Finset.mem_map]
      refine ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ Finset.mem_preimage.mp hj, fun hx ↦
        ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_preimage.mpr hx, rfl⟩⟩
    have hins : insert k (S'.map emb) = S := by rw [hmap, Finset.insert_erase hk_mem]
    refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hins⟩
    rw [← Finset.card_pos, ← Finset.card_map emb, hmap]
    have hcard := (Finset.mem_filter.mp hS).2.1
    rw [Finset.card_erase_of_mem hk_mem]
    omega
  rw [hpart, h1, h2]

private lemma sliceNoise_abs_add_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {b : Ω[ι] → ℝ} (hb : IsBoolValued b)
    (y : Ω[{j : ι // j ≠ k}]) :
    |noiseOp ρ (fun z ↦ (b (sliceBool k false z) + b (sliceBool k true z)) / 2) y| +
      |noiseOp ρ (fun z ↦ (b (sliceBool k false z) - b (sliceBool k true z)) / 2) y| ≤ 1 := by
  let f₀ : Ω[{j : ι // j ≠ k}] → ℝ :=
    fun z ↦ (b (sliceBool k false z) + b (sliceBool k true z)) / 2
  let f₁ : Ω[{j : ι // j ≠ k}] → ℝ :=
    fun z ↦ (b (sliceBool k false z) - b (sliceBool k true z)) / 2
  have hsum_eq : (fun z ↦ f₀ z + f₁ z) = fun z ↦ b (sliceBool k false z) :=
    funext fun z ↦ by dsimp [f₀, f₁]; ring
  have hdiff_eq : (fun z ↦ f₀ z - f₁ z) = fun z ↦ b (sliceBool k true z) :=
    funext fun z ↦ by dsimp [f₀, f₁]; ring
  have hle_b : ∀ (c : Bool) (z : Ω[{j : ι // j ≠ k}]), b (sliceBool k c z) ≤ 1 := fun c z ↦ by
    rcases hb (sliceBool k c z) with h | h <;> linarith
  have hge_b : ∀ (c : Bool) (z : Ω[{j : ι // j ≠ k}]), -1 ≤ b (sliceBool k c z) := fun c z ↦ by
    rcases hb (sliceBool k c z) with h | h <;> linarith
  have hadd_le : |noiseOp ρ f₀ y + noiseOp ρ f₁ y| ≤ 1 := by
    have ha := congr_fun (noiseOp_add ρ f₀ f₁) y
    rw [← ha, hsum_eq]
    exact abs_le.mpr
      ⟨by simpa only [noiseOp_const] using noiseOp_mono hρ (hge_b false) y,
       by simpa only [noiseOp_const] using noiseOp_mono hρ (hle_b false) y⟩
  have hsub_le : |noiseOp ρ f₀ y - noiseOp ρ f₁ y| ≤ 1 := by
    have hs := congr_fun (noiseOp_sub ρ f₀ f₁) y
    rw [← hs, hdiff_eq]
    exact abs_le.mpr
      ⟨by simpa only [noiseOp_const] using noiseOp_mono hρ (hge_b true) y,
       by simpa only [noiseOp_const] using noiseOp_mono hρ (hle_b true) y⟩
  have hmax : ∀ u v : ℝ, |u| + |v| = max |u + v| |u - v| := fun u v ↦ by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hu, abs_of_nonneg hv, abs_of_nonneg (add_nonneg hu hv)]
      exact (max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)).symm
    · rw [abs_of_nonneg hu, abs_of_nonpos hv, abs_of_nonneg (sub_nonneg.mpr (by linarith))]
      exact (max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)).symm
    · rw [abs_of_nonpos hu, abs_of_nonneg hv, abs_of_nonpos (sub_nonpos.mpr (by linarith))]
      have h_eq : -u + v = -(u - v) := by ring
      have h_le : |u + v| ≤ -(u - v) := abs_le.mpr ⟨by linarith, by linarith⟩
      exact h_eq.trans (max_eq_right h_le).symm
    · rw [abs_of_nonpos hu, abs_of_nonpos hv, abs_of_nonpos (add_nonpos hu hv)]
      have h_eq : -u + -v = -(u + v) := by ring
      have h_le : |u - v| ≤ -(u + v) := abs_le.mpr ⟨by linarith, by linarith⟩
      exact h_eq.trans (max_eq_left h_le).symm
  rw [hmax]
  exact max_le hadd_le hsub_le

private lemma sliceAvg_fourierWeight_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Ω[ι] → ℝ} (hb : IsBoolValued b) (k : ι)
    (hξ_pos : 0 < highDegFourierWeight b)
    (hγ_exp : (1 - fourierCoeff b {k}) + |cubeExpect b| ≤ (Real.exp 1)⁻¹)
    (hγ_log_le : ((1 - fourierCoeff b {k}) + |cubeExpect b|) *
      Real.log (1 / ((1 - fourierCoeff b {k}) + |cubeExpect b|)) ≤ 1 / 1000)
    (hγ_le : (1 - fourierCoeff b {k}) + |cubeExpect b| ≤ 1 / 1000) :
    fourierWeight 1 (fun y : Ω[{j : ι // j ≠ k}] ↦
      (b (sliceBool k false y) + b (sliceBool k true y)) / 2) ≤
        1 / 10 * highDegFourierWeight b := by
  set μ : ℝ := cubeExpect b
  set δ : ℝ := 1 - fourierCoeff b {k}
  set ξ : ℝ := highDegFourierWeight b
  have hδ_nn : 0 ≤ δ := by
    have hpar := IsBoolValued.highDegFourierWeight_eq hb
    have hfk_le_fw : fourierCoeff b {k} ^ 2 ≤ fourierWeight 1 b := by
      rw [fourierWeight_def, Finset.powersetCard_one, Finset.sum_map]
      exact Finset.single_le_sum (f := fun i : ι ↦ fourierCoeff b {i} ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hfk_sq_le : fourierCoeff b {k} ^ 2 ≤ 1 := by
      linarith only [hpar, hfk_le_fw, sq_nonneg μ, highDegFourierWeight_nonneg b]
    have hfk_le1 : fourierCoeff b {k} ≤ 1 := by
      nlinarith only [hfk_sq_le, sq_nonneg (fourierCoeff b {k} - 1)]
    dsimp [δ]; linarith only [hfk_le1]
  let ι' := {j : ι // j ≠ k}
  let f₀ : Ω[ι'] → ℝ := fun y ↦ (b (sliceBool k false y) + b (sliceBool k true y)) / 2
  let f₁ : Ω[ι'] → ℝ := fun y ↦ (b (sliceBool k false y) - b (sliceBool k true y)) / 2
  have hf_vals : ∀ y : Ω[ι'],
      (f₀ y = 1 ∧ f₁ y = 0) ∨ (f₀ y = -1 ∧ f₁ y = 0) ∨
        (f₀ y = 0 ∧ f₁ y = 1) ∨ (f₀ y = 0 ∧ f₁ y = -1) := fun y ↦ by
    dsimp [f₀, f₁]
    rcases hb (sliceBool k false y) with h0 | h0 <;> rcases hb (sliceBool k true y) with h1 | h1
    · exact Or.inl ⟨by norm_num [h0, h1], by norm_num [h0, h1]⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by norm_num [h0, h1], by norm_num [h0, h1]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by norm_num [h0, h1], by norm_num [h0, h1]⟩))
    · exact Or.inr (Or.inl ⟨by norm_num [h0, h1], by norm_num [h0, h1]⟩)
  have hf_sq_sum : ∀ y : Ω[ι'], f₀ y ^ 2 + f₁ y ^ 2 = 1 := fun y ↦ by
    rcases hf_vals y with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rw [h0, h1] <;> norm_num
  have hf0_abs_eq_sq : ∀ y : Ω[ι'], |f₀ y| = f₀ y ^ 2 := fun y ↦ by
    rcases hf_vals y with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> rw [h0] <;> norm_num
  have hf0_exp : cubeExpect f₀ = μ := by
    have h0 := fourierCoeff_sliceAvg k b ∅
    rw [Finset.map_empty, fourierCoeff_empty, fourierCoeff_empty] at h0
    exact h0
  have hf1_exp : cubeExpect f₁ = fourierCoeff b {k} := by
    have h1 := fourierCoeff_sliceDiff k b ∅
    rw [Finset.map_empty, show insert k (∅ : Finset ι) = {k} from Finset.insert_eq k ∅,
      fourierCoeff_empty] at h1
    exact h1
  have hξ_eq : ξ = highDegFourierWeight f₀ + cubeVar f₁ := highDegFourierWeight_eq_slice k b
  have hf1_sq_exp : cubeExpect (fun y ↦ f₁ y ^ 2) = (1 - δ) ^ 2 + cubeVar f₁ := by
    have hv := cubeVar_eq_sub f₁
    rw [hf1_exp, show fourierCoeff b {k} = 1 - δ by dsimp [δ]; ring] at hv
    linarith only [hv]
  have hf0_sq_exp : cubeExpect (fun y ↦ f₀ y ^ 2) = 2 * δ - δ ^ 2 - cubeVar f₁ := by
    have hsum : cubeExpect (fun y ↦ f₀ y ^ 2) + cubeExpect (fun y ↦ f₁ y ^ 2) = 1 := by
      rw [← cubeExpect_add]
      simp_rw [hf_sq_sum, cubeExpect_const]
    linarith only [hsum, hf1_sq_exp]
  have hf0_sq_le : cubeExpect (fun y ↦ f₀ y ^ 2) ≤ 2 * δ := by
    linarith only [hf0_sq_exp, sq_nonneg δ, cubeVar_nonneg f₁]
  have hparseval_id : 2 * δ = δ ^ 2 + μ ^ 2 + fourierWeight 1 f₀ + ξ := by
    have hp0 := cubeExpect_sq_add_fourierWeight_one_add_highDeg f₀
    rw [hf0_exp] at hp0
    linarith only [hp0, hf0_sq_exp, hξ_eq]
  have hμ_le_2δ : |μ| ≤ 2 * δ := by
    have habs_le : |cubeExpect f₀| ≤ cubeExpect (fun y ↦ |f₀ y|) := abs_le.mpr
      ⟨by rw [neg_le, ← cubeExpect_neg]; exact cubeExpect_mono fun y ↦ neg_le_abs (f₀ y),
       cubeExpect_mono fun y ↦ le_abs_self (f₀ y)⟩
    simp_rw [hf0_abs_eq_sq] at habs_le
    rw [hf0_exp] at habs_le
    exact habs_le.trans hf0_sq_le
  have hδ_pos : 0 < δ := by
    rcases eq_or_lt_of_le hδ_nn with h0 | hpos
    · have hδ0 : δ = 0 := h0.symm
      have hsq0 : cubeExpect (fun y ↦ f₀ y ^ 2) = 0 :=
        le_antisymm (by linarith only [hf0_sq_le, hδ0]) (cubeExpect_nonneg fun _ ↦ sq_nonneg _)
      have hvar0 : cubeVar f₁ = 0 := by
        rw [hδ0] at hf0_sq_exp
        linarith only [hf0_sq_exp, hsq0, cubeVar_nonneg f₁]
      have hf0_zero : f₀ = 0 := funext fun y ↦
        sq_eq_zero_iff.mp ((cubeExpect_eq_zero_iff_of_nonneg fun _ ↦ sq_nonneg _).mp hsq0 y)
      have hξ0 : ξ = 0 := by
        rw [hξ_eq, hf0_zero, highDegFourierWeight_def]
        simp [hvar0]
      exact absurd hξ0 hξ_pos.ne'
    · exact hpos
  let g_plus : Ω[ι'] → ℝ := fun y ↦ (f₀ y ^ 2 + f₀ y) / 2
  let g_minus : Ω[ι'] → ℝ := fun y ↦ (f₀ y ^ 2 - f₀ y) / 2
  have hg_01 : (∀ y, g_plus y = 0 ∨ g_plus y = 1) ∧ (∀ y, g_minus y = 0 ∨ g_minus y = 1) := by
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · dsimp [g_plus]; rcases hf_vals y with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
        [exact Or.inr (by norm_num [h0]); exact Or.inl (by norm_num [h0]);
         exact Or.inl (by norm_num [h0]); exact Or.inl (by norm_num [h0])]
    · dsimp [g_minus]; rcases hf_vals y with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
        [exact Or.inl (by norm_num [h0]); exact Or.inr (by norm_num [h0]);
         exact Or.inl (by norm_num [h0]); exact Or.inl (by norm_num [h0])]
  have hg_nn : (∀ y, 0 ≤ g_plus y) ∧ (∀ y, 0 ≤ g_minus y) :=
    ⟨fun y ↦ by rcases hg_01.1 y with h | h <;> linarith only [h],
     fun y ↦ by rcases hg_01.2 y with h | h <;> linarith only [h]⟩
  have hg_sum_exp : cubeExpect g_plus + cubeExpect g_minus ≤ 2 * δ := by
    rw [← cubeExpect_add, show (fun y ↦ g_plus y + g_minus y) = fun y ↦ f₀ y ^ 2 from
      funext fun _ ↦ by dsimp [g_plus, g_minus]; ring]
    exact hf0_sq_le
  have hδ_le_γ : δ ≤ 1 / 1000 := (le_add_of_nonneg_right (abs_nonneg μ)).trans hγ_le
  have h2δ_exp : 2 * δ ≤ (Real.exp 1)⁻¹ := by
    have h1_3 : (1 : ℝ) / 3 ≤ (Real.exp 1)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
    linarith only [hδ_le_γ, h1_3]
  have hfw_g : ∀ {h : Ω[ι'] → ℝ}, (∀ y, h y = 0 ∨ h y = 1) → cubeExpect h ≤ 2 * δ →
      fourierWeight 1 h ≤ 8 * Real.exp 1 * δ ^ 2 * Real.log (1 / δ) := fun {h} hh hexp ↦ by
    have hh0 : 0 ≤ cubeExpect h :=
      cubeExpect_nonneg fun y ↦ by rcases hh y with hx | hx <;> linarith only [hx]
    have hct := fourierWeight_one_le_mul_sq_log_of_zero_one_valued hh (hexp.trans h2δ_exp)
    have hmono := mul_log_inv_mono hh0 hexp h2δ_exp
    have hsq_mono : cubeExpect h ^ 2 * Real.log (1 / cubeExpect h) ≤
        (2 * δ) ^ 2 * Real.log (1 / (2 * δ)) := by
      rw [sq, mul_assoc, sq, mul_assoc]
      exact mul_le_mul hexp hmono
        (by simpa only [zero_mul] using mul_log_inv_mono le_rfl hh0 (hexp.trans h2δ_exp))
        (by linarith only [hδ_pos])
    have hlog_le : Real.log (1 / (2 * δ)) ≤ Real.log (1 / δ) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hδ_pos (by linarith only [hδ_pos]))
    have h1 : (2 * δ) ^ 2 * Real.log (1 / (2 * δ)) ≤ 4 * δ ^ 2 * Real.log (1 / δ) := by
      have hm := mul_le_mul_of_nonneg_left hlog_le (sq_nonneg (2 * δ))
      linarith only [hm]
    rw [mul_assoc (2 * Real.exp 1)] at hct
    have h2 := hct.trans (mul_le_mul_of_nonneg_left (hsq_mono.trans h1) (by positivity))
    linarith only [h2]
  have hg_plus_fw := hfw_g hg_01.1 (by linarith only [hg_sum_exp, cubeExpect_nonneg hg_nn.2])
  have hg_minus_fw := hfw_g hg_01.2 (by linarith only [hg_sum_exp, cubeExpect_nonneg hg_nn.1])
  have hfw_f0 : fourierWeight 1 f₀ ≤ 96 * δ ^ 2 * Real.log (1 / δ) := by
    have hf0_sub : f₀ = fun y ↦ g_plus y - g_minus y :=
      funext fun _ ↦ by dsimp [g_plus, g_minus]; ring
    have hfw_sub : fourierWeight 1 f₀ ≤ 2 * (fourierWeight 1 g_plus + fourierWeight 1 g_minus) := by
      rw [fourierWeight_def, fourierWeight_def, fourierWeight_def, Finset.powersetCard_one,
        Finset.sum_map, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [Function.Embedding.coeFn_mk]
      rw [hf0_sub, fourierCoeff_sub]
      nlinarith only [sq_nonneg (fourierCoeff g_plus {j} + fourierCoeff g_minus {j})]
    have hlog_nn : 0 ≤ Real.log (1 / δ) := by
      have h1 := one_le_log_inv_local hδ_pos (by linarith only [h2δ_exp, hδ_pos])
      linarith only [h1]
    have h96 : 32 * Real.exp 1 * δ ^ 2 * Real.log (1 / δ) ≤ 96 * δ ^ 2 * Real.log (1 / δ) := by
      have hmul : 32 * Real.exp 1 ≤ 96 := by linarith only [Real.exp_one_lt_three]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmul (sq_nonneg δ)) hlog_nn
    linarith only [hfw_sub, hg_plus_fw, hg_minus_fw, h96]
  have hδ_log_le : δ * Real.log (1 / δ) ≤ 1 / 1000 :=
    (mul_log_inv_mono hδ_nn (le_add_of_nonneg_right (abs_nonneg μ)) hγ_exp).trans hγ_log_le
  have hfw_lin : fourierWeight 1 f₀ ≤ 96 * (1 / 1000 : ℝ) * δ := by
    have hrew : 96 * δ ^ 2 * Real.log (1 / δ) = 96 * (δ * Real.log (1 / δ)) * δ := by ring
    rw [hrew] at hfw_f0
    exact hfw_f0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hδ_log_le (by norm_num)) hδ_pos.le)
  have hμ_sq_le : μ ^ 2 ≤ 4 * δ ^ 2 := by
    rw [← sq_abs μ]; nlinarith only [hμ_le_2δ, abs_nonneg μ]
  have hδ_sq_le : δ ^ 2 ≤ (1 / 1000 : ℝ) * δ := by
    nlinarith only [hδ_le_γ, hδ_pos]
  have hδ_le_ξ : δ ≤ 2 / 3 * ξ := by
    linarith only [hparseval_id, hμ_sq_le, hδ_sq_le, hfw_lin, hξ_pos]
  linarith only [hfw_lin, hδ_le_ξ, hξ_pos]

private lemma sliceNoise_expect_one_sub_sq_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_le1 : ρ ≤ 1) {b : Ω[ι] → ℝ} (hb : IsBoolValued b) :
    (1 - ρ ^ 2) * highDegFourierWeight b ≤
      cubeExpect (fun y : Ω[{j : ι // j ≠ k}] ↦
        1 - noiseOp ρ (fun z ↦ (b (sliceBool k false z) - b (sliceBool k true z)) / 2) y ^ 2 -
          noiseOp ρ (fun z ↦ (b (sliceBool k false z) + b (sliceBool k true z)) / 2) y ^ 2) := by
  set lam : ℝ := ρ ^ 2
  have hlam_nn : 0 ≤ lam := sq_nonneg ρ
  have hlam_le1 : lam ≤ 1 := by dsimp [lam]; nlinarith only [hρ_nn, hρ_le1]
  let ι' := {j : ι // j ≠ k}
  let f₀ : Ω[ι'] → ℝ := fun y ↦ (b (sliceBool k false y) + b (sliceBool k true y)) / 2
  let f₁ : Ω[ι'] → ℝ := fun y ↦ (b (sliceBool k false y) - b (sliceBool k true y)) / 2
  let q : Ω[ι'] → ℝ := noiseOp ρ f₀
  let p : Ω[ι'] → ℝ := noiseOp ρ f₁
  have hf_sq_sum : ∀ y : Ω[ι'], f₀ y ^ 2 + f₁ y ^ 2 = 1 := fun y ↦ by
    dsimp [f₀, f₁]
    rcases hb (sliceBool k false y) with h0 | h0 <;> rcases hb (sliceBool k true y) with h1 | h1 <;>
      norm_num [h0, h1]
  have h_eq : cubeExpect (fun y ↦ 1 - p y ^ 2 - q y ^ 2) =
      (∑ S' : Finset ι', (1 - lam ^ S'.card) * fourierCoeff f₀ S' ^ 2) +
        (∑ S' : Finset ι', (1 - lam ^ S'.card) * fourierCoeff f₁ S' ^ 2) := by
    have hpq_sq : cubeExpect (fun y ↦ f₀ y ^ 2) + cubeExpect (fun y ↦ f₁ y ^ 2) = 1 := by
      rw [← cubeExpect_add]; simp_rw [hf_sq_sum, cubeExpect_const]
    have hq_fc : ∀ S' : Finset ι',
        fourierCoeff q S' ^ 2 = lam ^ S'.card * fourierCoeff f₀ S' ^ 2 := fun S' ↦ by
      dsimp [q, lam]; rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm S'.card 2, pow_mul]
    have hp_fc : ∀ S' : Finset ι',
        fourierCoeff p S' ^ 2 = lam ^ S'.card * fourierCoeff f₁ S' ^ 2 := fun S' ↦ by
      dsimp [p, lam]; rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm S'.card 2, pow_mul]
    calc cubeExpect (fun y ↦ 1 - p y ^ 2 - q y ^ 2)
        = (cubeExpect (fun y ↦ f₀ y ^ 2) + cubeExpect (fun y ↦ f₁ y ^ 2)) -
            cubeExpect (fun y ↦ p y ^ 2) - cubeExpect (fun y ↦ q y ^ 2) := by
          rw [cubeExpect_sub, cubeExpect_sub, cubeExpect_const, hpq_sq]
      _ = ((∑ S' : Finset ι', fourierCoeff f₀ S' ^ 2) -
            (∑ S' : Finset ι', fourierCoeff q S' ^ 2)) +
          ((∑ S' : Finset ι', fourierCoeff f₁ S' ^ 2) -
            (∑ S' : Finset ι', fourierCoeff p S' ^ 2)) := by
          rw [parseval f₀, parseval f₁, parseval q, parseval p]; ring
      _ = (∑ S' : Finset ι', (1 - lam ^ S'.card) * fourierCoeff f₀ S' ^ 2) +
          (∑ S' : Finset ι', (1 - lam ^ S'.card) * fourierCoeff f₁ S' ^ 2) := by
          simp_rw [hq_fc, hp_fc, ← Finset.sum_sub_distrib]
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs1 : (1 - lam) * highDegFourierWeight f₀ ≤
      ∑ S' : Finset ι', (1 - lam ^ S'.card) * fourierCoeff f₀ S' ^ 2 := by
    rw [highDegFourierWeight_def, Finset.mul_sum]
    refine (Finset.sum_le_sum fun S' hS' ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun S' ↦ ?_)
    · have hgt : 1 ≤ S'.card := by have h := (Finset.mem_filter.mp hS').2; omega
      have hpow : lam ^ S'.card ≤ lam := by
        simpa only [pow_one] using pow_le_pow_of_le_one hlam_nn hlam_le1 hgt
      exact mul_le_mul_of_nonneg_right (by linarith only [hpow]) (sq_nonneg _)
    · have hpow : lam ^ S'.card ≤ 1 := pow_le_one₀ hlam_nn hlam_le1
      exact mul_nonneg (by linarith only [hpow]) (sq_nonneg _)
  have hs2 : (1 - lam) * cubeVar f₁ ≤
      ∑ S' : Finset ι', (1 - lam ^ S'.card) * fourierCoeff f₁ S' ^ 2 := by
    rw [cubeVar_eq_sum_fourierCoeff_sq, Finset.mul_sum]
    refine (Finset.sum_le_sum fun S' hS' ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun S' ↦ ?_)
    · have hgt : 1 ≤ S'.card := (Finset.mem_filter.mp hS').2.card_pos
      have hpow : lam ^ S'.card ≤ lam := by
        simpa only [pow_one] using pow_le_pow_of_le_one hlam_nn hlam_le1 hgt
      exact mul_le_mul_of_nonneg_right (by linarith only [hpow]) (sq_nonneg _)
    · have hpow : lam ^ S'.card ≤ 1 := pow_le_one₀ hlam_nn hlam_le1
      exact mul_nonneg (by linarith only [hpow]) (sq_nonneg _)
  have hξ_eq : highDegFourierWeight b = highDegFourierWeight f₀ + cubeVar f₁ :=
    highDegFourierWeight_eq_slice k b
  change (1 - lam) * highDegFourierWeight b ≤ cubeExpect (fun y ↦ 1 - p y ^ 2 - q y ^ 2)
  rw [hξ_eq, mul_add]
  linarith only [h_eq, hs1, hs2]

private lemma samorodnitsky_near_dictator_reduced {ι : Type*} [Fintype ι] {α : ℝ}
    (hα0 : 0 ≤ α) (hα_lt : α < 1 / 2) {b : Ω[ι] → ℝ} (hb : IsBoolValued b) (k : ι)
    (hξ_pos : 0 < highDegFourierWeight b)
    (hγ_exp : (1 - fourierCoeff b {k}) + |cubeExpect b| ≤ (Real.exp 1)⁻¹)
    (hγ_c₁ : (1 - 2 * α) ^ 2 + ((1 - fourierCoeff b {k}) + |cubeExpect b|) *
      Real.log (1 / ((1 - fourierCoeff b {k}) + |cubeExpect b|)) ≤ 1 / 1000) :
    noisyMutualInfo α b ≤ bscCapacity α := by
  classical
  set ρ : ℝ := 1 - 2 * α
  set lam : ℝ := ρ ^ 2
  set μ : ℝ := cubeExpect b
  set δ : ℝ := 1 - fourierCoeff b {k}
  set γ : ℝ := δ + |μ|
  set ξ : ℝ := highDegFourierWeight b
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith only [hα_lt]
  have hρ_le1 : ρ ≤ 1 := by dsimp [ρ]; linarith only [hα0]
  have hlam_nn : 0 ≤ lam := sq_nonneg ρ
  have hδ_nn : 0 ≤ δ := by
    have hpar := IsBoolValued.highDegFourierWeight_eq hb
    have hfk_le_fw : fourierCoeff b {k} ^ 2 ≤ fourierWeight 1 b := by
      rw [fourierWeight_def, Finset.powersetCard_one, Finset.sum_map]
      exact Finset.single_le_sum (f := fun i : ι ↦ fourierCoeff b {i} ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hfk_sq_le : fourierCoeff b {k} ^ 2 ≤ 1 := by
      linarith only [hpar, hfk_le_fw, sq_nonneg μ, highDegFourierWeight_nonneg b]
    have hfk_le1 : fourierCoeff b {k} ≤ 1 := by
      nlinarith only [hfk_sq_le, sq_nonneg (fourierCoeff b {k} - 1)]
    dsimp [δ]; linarith only [hfk_le1]
  have hγ_nn : 0 ≤ γ := add_nonneg hδ_nn (abs_nonneg μ)
  have hγ_log_nn : 0 ≤ γ * Real.log (1 / γ) := by
    simpa only [zero_mul] using mul_log_inv_mono le_rfl hγ_nn hγ_exp
  have hlam_le : lam ≤ 1 / 1000 := by dsimp [lam, ρ]; linarith only [hγ_c₁, hγ_log_nn]
  have hρ_lt1 : ρ < 1 := by
    have hlt : lam < 1 := hlam_le.trans_lt (by norm_num)
    dsimp [lam] at hlt
    nlinarith only [hlt, hρ_pos]
  have hγ_log_le : γ * Real.log (1 / γ) ≤ 1 / 1000 := by
    dsimp [γ, δ, μ]; linarith only [hγ_c₁, hlam_nn]
  have hγ_le : γ ≤ 1 / 1000 := by
    rcases eq_or_lt_of_le hγ_nn with hγ0 | hγ_pos
    · rw [← hγ0]; norm_num
    · have hlog1 := one_le_log_inv_local hγ_pos hγ_exp
      nlinarith only [hγ_log_le, hlog1, hγ_pos]
  have hμ_abs_le : |μ| ≤ 1 / 1000 := (le_add_of_nonneg_left hδ_nn).trans hγ_le
  have hμ_lt_half : |μ| < 1 / 2 := hμ_abs_le.trans_lt (by norm_num)
  have hμ_lt1 : |μ| < 1 := hμ_lt_half.trans (by norm_num)
  let ι' := {j : ι // j ≠ k}
  let f₀ : Ω[ι'] → ℝ := fun y ↦ (b (sliceBool k false y) + b (sliceBool k true y)) / 2
  let f₁ : Ω[ι'] → ℝ := fun y ↦ (b (sliceBool k false y) - b (sliceBool k true y)) / 2
  have hf0_exp : cubeExpect f₀ = μ := by
    have h0 := fourierCoeff_sliceAvg k b ∅
    rw [Finset.map_empty, fourierCoeff_empty, fourierCoeff_empty] at h0
    exact h0
  have hξ_eq : ξ = highDegFourierWeight f₀ + cubeVar f₁ := highDegFourierWeight_eq_slice k b
  have hfw_f0_ξ : fourierWeight 1 f₀ ≤ 1 / 10 * ξ :=
    sliceAvg_fourierWeight_one_le hb k hξ_pos hγ_exp hγ_log_le hγ_le
  -- Combine the pointwise BSC deficit bound with the chi-square bound on q = T_ρ f₀
  let q : Ω[ι'] → ℝ := noiseOp ρ f₀
  let p : Ω[ι'] → ℝ := noiseOp ρ f₁
  have hqp_abs : ∀ y : Ω[ι'], |q y| + |p y| ≤ 1 := fun y ↦
    sliceNoise_abs_add_le_one k (abs_le.mpr ⟨by linarith only [hρ_pos], hρ_le1⟩) hb y
  have hq_abs1 : ∀ y : Ω[ι'], |q y| ≤ 1 := fun y ↦ by linarith only [hqp_abs y, abs_nonneg (p y)]
  have hpt_def : ∀ y : Ω[ι'],
      lam * (1 - p y ^ 2 - q y ^ 2) ≤
        symInfoPot ρ + symInfoPot (q y) -
          (symInfoPot (q y + ρ * p y) + symInfoPot (q y - ρ * p y)) / 2 := fun y ↦
    sq_mul_one_sub_le_symInfoPot_deficit (hqp_abs y) hρ_pos.le hρ_lt1
  have hexp_def :
      lam * cubeExpect (fun y ↦ 1 - p y ^ 2 - q y ^ 2) ≤
        symInfoPot ρ + cubeExpect (fun y ↦ symInfoPot (q y)) -
          cubeExpect (fun x ↦ symInfoPot (bscNoiseOp α b x)) := by
    have hslice_op :
        cubeExpect (fun x ↦ symInfoPot (bscNoiseOp α b x)) =
          cubeExpect (fun y ↦ (symInfoPot (q y + ρ * p y) + symInfoPot (q y - ρ * p y)) / 2) := by
      have hq_eq : ∀ y : Ω[ι'], q y = (noiseOp ρ (fun z ↦ b (sliceBool k false z)) y +
          noiseOp ρ (fun z ↦ b (sliceBool k true z)) y) / 2 := fun y ↦ by
        dsimp [q, f₀]
        rw [show (fun z ↦ (b (sliceBool k false z) + b (sliceBool k true z)) / 2) =
          fun z ↦ (1 / 2 : ℝ) * (b (sliceBool k false z) + b (sliceBool k true z)) from
          funext fun _ ↦ by ring, noiseOp_smul, noiseOp_add]
        dsimp only; ring
      have hp_eq : ∀ y : Ω[ι'], p y = (noiseOp ρ (fun z ↦ b (sliceBool k false z)) y -
          noiseOp ρ (fun z ↦ b (sliceBool k true z)) y) / 2 := fun y ↦ by
        dsimp [p, f₁]
        rw [show (fun z ↦ (b (sliceBool k false z) - b (sliceBool k true z)) / 2) =
          fun z ↦ (1 / 2 : ℝ) * (b (sliceBool k false z) - b (sliceBool k true z)) from
          funext fun _ ↦ by ring, noiseOp_smul, noiseOp_sub]
        dsimp only; ring
      have hf_slice : ∀ y : Ω[ι'],
          bscNoiseOp α b (sliceBool k false y) = q y + ρ * p y := fun y ↦ by
        rw [bscNoiseOp_def, show 1 - 2 * α = ρ from rfl, noiseOp_sliceBool_false k ρ b y,
          hq_eq y, hp_eq y]
      have ht_slice : ∀ y : Ω[ι'],
          bscNoiseOp α b (sliceBool k true y) = q y - ρ * p y := fun y ↦ by
        rw [bscNoiseOp_def, show 1 - 2 * α = ρ from rfl, noiseOp_sliceBool_true k ρ b y,
          hq_eq y, hp_eq y]
      rw [cubeExpect_eq_avg_sliceBool k (fun x ↦ symInfoPot (bscNoiseOp α b x))]
      simp_rw [hf_slice, ht_slice]
      rw [show (fun y ↦ (symInfoPot (q y + ρ * p y) + symInfoPot (q y - ρ * p y)) / 2) =
        fun y ↦ (1 / 2 : ℝ) * (symInfoPot (q y + ρ * p y) + symInfoPot (q y - ρ * p y)) from
        funext fun _ ↦ by ring, cubeExpect_smul, cubeExpect_add]
      ring
    have hm := cubeExpect_mono hpt_def
    have hrhs :
        cubeExpect (fun y ↦ symInfoPot ρ + symInfoPot (q y) -
          (symInfoPot (q y + ρ * p y) + symInfoPot (q y - ρ * p y)) / 2) =
        symInfoPot ρ + cubeExpect (fun y ↦ symInfoPot (q y)) -
          cubeExpect (fun y ↦ (symInfoPot (q y + ρ * p y) + symInfoPot (q y - ρ * p y)) / 2) := by
      rw [cubeExpect_sub, cubeExpect_add, cubeExpect_const]
    rw [cubeExpect_smul, hrhs] at hm
    linarith only [hm, hslice_op]
  have h1mpq_lb : (1 - lam) * ξ ≤ cubeExpect (fun y ↦ 1 - p y ^ 2 - q y ^ 2) :=
    sliceNoise_expect_one_sub_sq_ge k hρ_pos.le hρ_le1 hb
  have htermB_ub :
      cubeExpect (fun y ↦ symInfoPot (q y)) - symInfoPot μ ≤ 303 / 1000 * (lam * ξ) := by
    have hpt_chi : ∀ y : Ω[ι'],
        symInfoPot (q y) - symInfoPot μ -
          (Real.log (1 + μ) - Real.log (1 - μ)) * (q y - μ) ≤ 3 * (q y - μ) ^ 2 := fun y ↦ by
      have hchi := symInfoPot_chi_sq_le hμ_lt1 (hq_abs1 y)
      have hden : (3 : ℝ) / 4 ≤ 1 - μ ^ 2 := by
        rw [← sq_abs μ]; nlinarith only [hμ_lt_half, abs_nonneg μ]
      have hcoef : 2 / (1 - μ ^ 2) ≤ 3 :=
        (div_le_iff₀ (by linarith only [hden])).mpr (by linarith only [hden])
      have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (q y - μ))
      have hrew : 2 * (q y - μ) ^ 2 / (1 - μ ^ 2) = 2 / (1 - μ ^ 2) * (q y - μ) ^ 2 := by ring
      linarith only [hchi, hmul, hrew]
    have hexp_chi := cubeExpect_mono hpt_chi
    have hq_exp : cubeExpect q = μ := by
      dsimp [q]; rw [cubeExpect_noiseOp, hf0_exp]
    have hlin : cubeExpect (fun y ↦ (Real.log (1 + μ) - Real.log (1 - μ)) * (q y - μ)) = 0 := by
      rw [cubeExpect_smul, cubeExpect_sub, cubeExpect_const, hq_exp, sub_self, mul_zero]
    rw [cubeExpect_sub, cubeExpect_sub, cubeExpect_const, hlin, sub_zero,
      cubeExpect_smul] at hexp_chi
    have hvar_q : cubeExpect (fun y ↦ (q y - μ) ^ 2) ≤ 101 / 1000 * (lam * ξ) := by
      have hveq : cubeExpect (fun y ↦ (q y - μ) ^ 2) = cubeVar q := by
        rw [← hq_exp, cubeVar_def]
      rw [hveq, cubeVar_eq_sum_fourierCoeff_sq]
      have hq_fc : ∀ S' : Finset ι',
          fourierCoeff q S' ^ 2 = lam ^ S'.card * fourierCoeff f₀ S' ^ 2 := fun S' ↦ by
        dsimp [q, lam]; rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm S'.card 2, pow_mul]
      simp_rw [hq_fc]
      have hpart_q :
          (∑ S' ∈ Finset.univ.filter (fun S' : Finset ι' ↦ S'.Nonempty),
            lam ^ S'.card * fourierCoeff f₀ S' ^ 2) =
          lam * fourierWeight 1 f₀ +
            ∑ S' ∈ Finset.univ.filter (fun S' : Finset ι' ↦ 1 < S'.card),
              lam ^ S'.card * fourierCoeff f₀ S' ^ 2 := by
        have hflt : Finset.univ.filter (fun S' : Finset ι' ↦ S'.Nonempty) =
            Finset.univ.filter (fun S' : Finset ι' ↦ S'.card = 1) ∪
            Finset.univ.filter (fun S' : Finset ι' ↦ 1 < S'.card) := by
          ext S'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            ← Finset.card_pos]; omega
        have hdisj : Disjoint (Finset.univ.filter (fun S' : Finset ι' ↦ S'.card = 1))
            (Finset.univ.filter (fun S' : Finset ι' ↦ 1 < S'.card)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        rw [hflt, Finset.sum_union hdisj]
        congr 1
        rw [fourierWeight_def, Finset.mul_sum, ← Finset.univ_filter_card_eq]
        exact Finset.sum_congr rfl fun S' hS' ↦ by
          rw [(Finset.mem_filter.mp hS').2, pow_one]
      have hhigh_q :
          ∑ S' ∈ Finset.univ.filter (fun S' : Finset ι' ↦ 1 < S'.card),
            lam ^ S'.card * fourierCoeff f₀ S' ^ 2 ≤ lam ^ 2 * highDegFourierWeight f₀ := by
        rw [highDegFourierWeight_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun S' hS' ↦ ?_
        have hge2 : 2 ≤ S'.card := (Finset.mem_filter.mp hS').2
        have hpow : lam ^ S'.card ≤ lam ^ 2 := by
          have hpow' : lam ^ (S'.card - 2) ≤ 1 := pow_le_one₀ hlam_nn (by linarith only [hlam_le])
          calc lam ^ S'.card = lam ^ (2 + (S'.card - 2)) := by congr 1; omega
            _ = lam ^ 2 * lam ^ (S'.card - 2) := pow_add _ _ _
            _ ≤ lam ^ 2 * 1 := mul_le_mul_of_nonneg_left hpow' (sq_nonneg lam)
            _ = lam ^ 2 := mul_one _
        exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      have hhd_le : highDegFourierWeight f₀ ≤ ξ := by
        linarith only [hξ_eq, cubeVar_nonneg f₁]
      have hlam_fw : lam * fourierWeight 1 f₀ ≤ (1 / 10 : ℝ) * (lam * ξ) := by
        have hm := mul_le_mul_of_nonneg_left hfw_f0_ξ hlam_nn
        linarith only [hm]
      have hlam_sq : lam ^ 2 * highDegFourierWeight f₀ ≤ (1 / 1000 : ℝ) * (lam * ξ) := by
        have h1 : lam ^ 2 * highDegFourierWeight f₀ ≤ lam ^ 2 * ξ :=
          mul_le_mul_of_nonneg_left hhd_le (sq_nonneg lam)
        have h2 : lam ^ 2 * ξ ≤ (1 / 1000 : ℝ) * (lam * ξ) := by
          have hm := mul_le_mul_of_nonneg_right hlam_le (mul_nonneg hlam_nn hξ_pos.le)
          linarith only [hm]
        exact h1.trans h2
      linarith only [hpart_q, hhigh_q, hlam_fw, hlam_sq]
    linarith only [hexp_chi, hvar_q]
  -- Step 5: Translate `symInfoPot` back to `bscCapacity α - noisyMutualInfo α b`
  have hdiff_pot :
      0 ≤ symInfoPot ρ + symInfoPot μ - cubeExpect (fun x ↦ symInfoPot (bscNoiseOp α b x)) := by
    have h1 := mul_le_mul_of_nonneg_left h1mpq_lb hlam_nn
    have h2 : (999 / 1000 : ℝ) * (lam * ξ) ≤ lam * ((1 - lam) * ξ) := by
      have hm := mul_le_mul_of_nonneg_right
        (show (999 / 1000 : ℝ) ≤ 1 - lam by linarith only [hlam_le])
        (mul_nonneg hlam_nn hξ_pos.le)
      linarith only [hm]
    linarith only [hexp_def, htermB_ub, h1, h2, mul_nonneg hlam_nn hξ_pos.le]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcap_eq : symInfoPot ρ = 2 * Real.log 2 * bscCapacity α := by
    rw [symInfoPot_eq_two_mul_log_two_mul (by linarith only [hρ_pos]) hρ_le1,
      show (1 + ρ) / 2 = 1 - α by dsimp [ρ]; ring, bscCapacity_def, binaryEntropyBits_one_sub]
  have hμ_eq : symInfoPot μ = 2 * Real.log 2 * (1 - binaryEntropyBits ((1 + μ) / 2)) :=
    symInfoPot_eq_two_mul_log_two_mul (abs_le.mp hμ_lt1.le).1 (abs_le.mp hμ_lt1.le).2
  have hT_eq : cubeExpect (fun x ↦ symInfoPot (bscNoiseOp α b x)) =
      2 * Real.log 2 *
        (1 - cubeExpect (fun x ↦ binaryEntropyBits ((1 + bscNoiseOp α b x) / 2))) := by
    have hpt : ∀ x : Ω[ι], symInfoPot (bscNoiseOp α b x) =
        2 * Real.log 2 * (1 - binaryEntropyBits ((1 + bscNoiseOp α b x) / 2)) := fun x ↦ by
      have hρ_abs : |1 - 2 * α| ≤ 1 := abs_le.mpr ⟨by linarith only [hα_lt], by linarith only [hα0]⟩
      have hlb : -1 ≤ bscNoiseOp α b x := by
        rw [bscNoiseOp_def]
        have hm := noiseOp_mono hρ_abs (f := fun _ ↦ (-1 : ℝ)) (g := b)
          (fun z ↦ by rcases hb z with h | h <;> linarith only [h]) x
        simpa only [noiseOp_const] using hm
      have hub : bscNoiseOp α b x ≤ 1 := by
        rw [bscNoiseOp_def]
        have hm := noiseOp_mono hρ_abs (f := b) (g := fun _ ↦ (1 : ℝ))
          (fun z ↦ by rcases hb z with h | h <;> linarith only [h]) x
        simpa only [noiseOp_const] using hm
      exact symInfoPot_eq_two_mul_log_two_mul hlb hub
    simp_rw [hpt]
    rw [cubeExpect_smul, cubeExpect_sub, cubeExpect_const]
  rw [hcap_eq, hμ_eq, hT_eq] at hdiff_pot
  have hmul : 0 ≤ 2 * Real.log 2 * (bscCapacity α - noisyMutualInfo α b) := by
    rw [noisyMutualInfo_def]; linarith only [hdiff_pot]
  have hsub := (mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * Real.log 2)).mp hmul
  linarith only [hsub]

end NearDictatorProof

/-! ### Main Theorem: Samorodnitsky's Near-Dictatorship Mutual-Information Bound -/

/-- **Samorodnitsky's Near-Dictatorship Mutual-Information Bound** (Samorodnitsky, *IEEE Trans.
Inform. Theory* 62(10), 5446–5464, 2016): there exist universal constants $c_0 > 0$ and $c_1 > 0$
such that for every finite coordinate index type $\iota$, every crossover probability
$\alpha \in [0, 1]$ with squared correlation $\lambda = (1 - 2\alpha)^2$, every Boolean-valued
function $b : (\iota \to \mathrm{Bool}) \to \{-1, 1\}$, every coordinate $k \in \iota$, and every
sign $s \in \{1, -1\}$, if the high-degree Walsh–Fourier weight
$\xi = \sum_{|S| > 1} \widehat{b}(S)^2$ and the signed-dictatorship defect
$\gamma = (1 - s\,\widehat{b}(\{k\})) + |\mathbb{E}[b]|$ satisfy $\xi \le e^{-1}$,
$\gamma \le e^{-1}$, $\xi \sqrt{\ln(1 / \xi)} \le c_0$, and
$\lambda + \gamma \ln(1 / \gamma) \le c_1$, then $I_\alpha(b) \le C_{\mathrm{BSC}}(\alpha)$. -/
theorem samorodnitsky_near_dictator_noisyMutualInfo_le_bscCapacity.{u} :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ {ι : Type u} [Fintype ι] (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (b : Ω[ι] → ℝ), IsBoolValued b →
          ∀ (k : ι) (s : ℝ), (s = 1 ∨ s = -1) →
            highDegFourierWeight b ≤ (Real.exp 1)⁻¹ →
            (1 - s * fourierCoeff b {k}) + |cubeExpect b| ≤ (Real.exp 1)⁻¹ →
            highDegFourierWeight b *
              Real.sqrt (Real.log (1 / highDegFourierWeight b)) ≤ c₀ →
            (1 - 2 * α) ^ 2 +
              ((1 - s * fourierCoeff b {k}) + |cubeExpect b|) *
                Real.log (1 / ((1 - s * fourierCoeff b {k}) + |cubeExpect b|)) ≤ c₁ →
            noisyMutualInfo α b ≤ bscCapacity α := by
  refine ⟨1 / 1000, 1 / 1000, by norm_num, by norm_num, ?_⟩
  intro ι _ α hα b hb k s hs _ hγ_exp _ hγ_c₁
  rcases eq_or_lt_of_le (highDegFourierWeight_nonneg b) with hξ0 | hξ_pos
  · exact noisyMutualInfo_le_bscCapacity_of_hasFourierDegreeLE_one α hb
      (highDegFourierWeight_eq_zero_iff.mp hξ0.symm)
  · suffices h_s1 : ∀ {b' : Ω[ι] → ℝ}, IsBoolValued b' → 0 < highDegFourierWeight b' →
        (1 - fourierCoeff b' {k}) + |cubeExpect b'| ≤ (Real.exp 1)⁻¹ →
        (1 - 2 * α) ^ 2 + ((1 - fourierCoeff b' {k}) + |cubeExpect b'|) *
          Real.log (1 / ((1 - fourierCoeff b' {k}) + |cubeExpect b'|)) ≤ 1 / 1000 →
        noisyMutualInfo α b' ≤ bscCapacity α by
      rcases hs with rfl | rfl
      · simpa only [one_mul] using h_s1 hb hξ_pos (by simpa only [one_mul] using hγ_exp)
          (by simpa only [one_mul] using hγ_c₁)
      · have hnb : IsBoolValued (fun x ↦ -b x) := fun x ↦ by
          rcases hb x with h1 | hm1 <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
        have hξ' : 0 < highDegFourierWeight (fun x ↦ -b x) := by
          rwa [highDegFourierWeight_neg]
        have hcoeff' : 1 - fourierCoeff (fun x ↦ -b x) {k} = 1 - (-1) * fourierCoeff b {k} := by
          rw [fourierCoeff_neg]; ring
        have hexp' : |cubeExpect (fun x ↦ -b x)| = |cubeExpect b| := by
          rw [cubeExpect_neg, abs_neg]
        rw [← noisyMutualInfo_neg α b]
        exact h_s1 hnb hξ' (by rwa [hcoeff', hexp']) (by rwa [hcoeff', hexp'])
    intro b' hb' hξ' hγ'_exp hγ'_c₁
    rcases le_or_gt α (1 / 2) with hα_le | hα_gt
    · rcases eq_or_lt_of_le hα_le with rfl | hα_lt
      · rw [noisyMutualInfo_half, bscCapacity_half]
      · exact samorodnitsky_near_dictator_reduced hα.1 hα_lt hb' k hξ' hγ'_exp hγ'_c₁
    · have h1ma_nn : 0 ≤ 1 - α := by linarith [hα.2]
      have h1ma_lt : 1 - α < 1 / 2 := by linarith
      rw [← noisyMutualInfo_one_sub α b', ← bscCapacity_one_sub α]
      exact samorodnitsky_near_dictator_reduced h1ma_nn h1ma_lt hb' k hξ' hγ'_exp
        (by simpa only [show 1 - 2 * (1 - α) = -(1 - 2 * α) by ring, neg_sq] using hγ'_c₁)

/-! ### Sign-Free, Multiplicative-Defect, and Indicator Corollaries -/

/-- **Sign-Free Samorodnitsky Near-Dictatorship Bound**: choosing $s \in \{1, -1\}$ with
$s\,\widehat{b}(\{k\}) = |\widehat{b}(\{k\})|$ expresses the dictatorship defect directly via
$(1 - |\widehat{b}(\{k\})|) + |\mathbb{E}[b]|$. -/
theorem samorodnitsky_near_dictator_abs_noisyMutualInfo_le_bscCapacity.{u} :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ {ι : Type u} [Fintype ι] (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (b : Ω[ι] → ℝ), IsBoolValued b →
          ∀ (k : ι),
            highDegFourierWeight b ≤ (Real.exp 1)⁻¹ →
            (1 - |fourierCoeff b {k}|) + |cubeExpect b| ≤ (Real.exp 1)⁻¹ →
            highDegFourierWeight b *
              Real.sqrt (Real.log (1 / highDegFourierWeight b)) ≤ c₀ →
            (1 - 2 * α) ^ 2 +
              ((1 - |fourierCoeff b {k}|) + |cubeExpect b|) *
                Real.log (1 / ((1 - |fourierCoeff b {k}|) + |cubeExpect b|)) ≤ c₁ →
            noisyMutualInfo α b ≤ bscCapacity α := by
  obtain ⟨c₀, c₁, hc₀, hc₁, hSam⟩ :=
    samorodnitsky_near_dictator_noisyMutualInfo_le_bscCapacity.{u}
  refine ⟨c₀, c₁, hc₀, hc₁, ?_⟩
  intro ι _ α hα b hb k hξ_exp hγ_exp hξ_c₀ hγ_c₁
  rcases le_or_gt 0 (fourierCoeff b {k}) with hnonneg | hneg
  · have habs : |fourierCoeff b {k}| = 1 * fourierCoeff b {k} := by
      rw [abs_of_nonneg hnonneg, one_mul]
    rw [habs] at hγ_exp hγ_c₁
    exact hSam α hα b hb k 1 (Or.inl rfl) hξ_exp hγ_exp hξ_c₀ hγ_c₁
  · have habs : |fourierCoeff b {k}| = (-1) * fourierCoeff b {k} := by
      rw [abs_of_neg hneg]; ring
    rw [habs] at hγ_exp hγ_c₁
    exact hSam α hα b hb k (-1) (Or.inr rfl) hξ_exp hγ_exp hξ_c₀ hγ_c₁

/-- **Samorodnitsky Near-Dictatorship Bound in Multiplicative Defect Coordinates**: when
$|\mathbb{E}[b]| = 2\beta$ and $s\,\widehat{b}(\{k\}) = (1 - \alpha_{\mathrm{def}})(1 - 2\beta)$
with $\alpha_{\mathrm{def}}, \beta \ge 0$ and $\gamma = \alpha_{\mathrm{def}} + \beta \le e^{-1}/4$,
smallness of $\xi \sqrt{\ln(1 / \xi)}$ and $(1 - 2\alpha)^2 + \gamma \ln(1 / \gamma)$ implies
$I_\alpha(b) \le C_{\mathrm{BSC}}(\alpha)$. -/
theorem samorodnitsky_near_dictator_defect_params_le_bscCapacity.{u} :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ {ι : Type u} [Fintype ι] (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (b : Ω[ι] → ℝ), IsBoolValued b →
          ∀ (k : ι) (s α_def β : ℝ), (s = 1 ∨ s = -1) →
            0 ≤ α_def → 0 ≤ β →
            |cubeExpect b| = 2 * β →
            s * fourierCoeff b {k} = (1 - α_def) * (1 - 2 * β) →
            highDegFourierWeight b ≤ (Real.exp 1)⁻¹ →
            α_def + β ≤ (Real.exp 1)⁻¹ / 4 →
            highDegFourierWeight b *
              Real.sqrt (Real.log (1 / highDegFourierWeight b)) ≤ c₀ →
            (1 - 2 * α) ^ 2 + (α_def + β) * Real.log (1 / (α_def + β)) ≤ c₁ →
            noisyMutualInfo α b ≤ bscCapacity α := by
  obtain ⟨c₀, c₁, hc₀, hc₁, hSam⟩ :=
    samorodnitsky_near_dictator_noisyMutualInfo_le_bscCapacity.{u}
  refine ⟨c₀, c₁ / 4, hc₀, by linarith, ?_⟩
  intro ι _ α hα b hb k s α_def β hs hα_nn hβ_nn hβ_eq hfk_eq hξ_exp hγ_exp hξ_c₀ hγ_c₁
  set γ : ℝ := α_def + β
  set γ_lin : ℝ := (1 - s * fourierCoeff b {k}) + |cubeExpect b|
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_inv_le : (Real.exp 1)⁻¹ ≤ 1 / 2 :=
    (inv_le_inv₀ (Real.exp_pos 1) zero_lt_two).mpr hexp_ge2 |>.trans_eq (by norm_num)
  have h1m2β_nn : 0 ≤ 1 - 2 * β := by linarith
  have h1m2β_le1 : 1 - 2 * β ≤ 1 := by linarith
  have hγ_lin_eq : γ_lin = α_def * (1 - 2 * β) + 4 * β := by
    dsimp [γ_lin]; rw [hfk_eq, hβ_eq]; ring
  have hγ_lin_nn : 0 ≤ γ_lin := by rw [hγ_lin_eq]; positivity
  have hγ_lin_le_4γ : γ_lin ≤ 4 * γ := by
    rw [hγ_lin_eq]; dsimp [γ]; nlinarith [mul_le_of_le_one_right hα_nn h1m2β_le1]
  have h4γ_exp : 4 * γ ≤ (Real.exp 1)⁻¹ := by linarith
  have hγ_lin_exp : γ_lin ≤ (Real.exp 1)⁻¹ := hγ_lin_le_4γ.trans h4γ_exp
  refine hSam α hα b hb k s hs hξ_exp hγ_lin_exp hξ_c₀ ?_
  change (1 - 2 * α) ^ 2 + γ_lin * Real.log (1 / γ_lin) ≤ c₁
  rcases eq_or_lt_of_le (add_nonneg hα_nn hβ_nn : 0 ≤ γ) with hγ0 | hγ_pos
  · have hγ0' : γ = 0 := hγ0.symm
    have hlin0 : γ_lin = 0 := le_antisymm (by linarith) hγ_lin_nn
    rw [hlin0, zero_mul, add_zero]
    rw [hγ0', zero_mul, add_zero] at hγ_c₁
    linarith [sq_nonneg (1 - 2 * α)]
  · have hmono := mul_log_inv_mono hγ_lin_nn hγ_lin_le_4γ h4γ_exp
    have hlog4 : Real.log (1 / (4 * γ)) ≤ Real.log (1 / γ) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hγ_pos (by linarith))
    have h4mul : (4 * γ) * Real.log (1 / (4 * γ)) ≤ 4 * (γ * Real.log (1 / γ)) := by
      have h := mul_le_mul_of_nonneg_left hlog4 (by positivity : 0 ≤ 4 * γ)
      linarith
    linarith [sq_nonneg (1 - 2 * α)]

/-- **$\{0, 1\}$-Valued Indicator Form of Samorodnitsky's Near-Dictatorship Bound**: transport of
`PaperLib.BooleanFunction.samorodnitsky_near_dictator_abs_noisyMutualInfo_le_bscCapacity` along
$b(x) = 2 f(x) - 1$ for $\{0, 1\}$-valued indicators
$f : (\iota \to \mathrm{Bool}) \to \{0, 1\}$. -/
theorem samorodnitsky_near_dictator_indicator_le_bscCapacity.{u} :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ {ι : Type u} [Fintype ι] (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (f : Ω[ι] → ℝ), (∀ x, f x = 0 ∨ f x = 1) →
          ∀ (k : ι),
            4 * highDegFourierWeight f ≤ (Real.exp 1)⁻¹ →
            (1 - 2 * |fourierCoeff f {k}|) + |2 * cubeExpect f - 1| ≤ (Real.exp 1)⁻¹ →
            (4 * highDegFourierWeight f) *
              Real.sqrt (Real.log (1 / (4 * highDegFourierWeight f))) ≤ c₀ →
            (1 - 2 * α) ^ 2 +
              ((1 - 2 * |fourierCoeff f {k}|) + |2 * cubeExpect f - 1|) *
                Real.log (1 / ((1 - 2 * |fourierCoeff f {k}|) + |2 * cubeExpect f - 1|)) ≤ c₁ →
            noisyIndicatorMutualInfo α f ≤ bscCapacity α := by
  obtain ⟨c₀, c₁, hc₀, hc₁, hSam⟩ :=
    samorodnitsky_near_dictator_abs_noisyMutualInfo_le_bscCapacity.{u}
  refine ⟨c₀, c₁, hc₀, hc₁, ?_⟩
  intro ι _ α hα f hf k hξ_exp hγ_exp hξ_c₀ hγ_c₁
  let b : Ω[ι] → ℝ := fun x ↦ 2 * f x - 1
  have hb : IsBoolValued b := fun x ↦ by
    rcases hf x with hx | hx
    · exact Or.inr (by simp [b, hx])
    · exact Or.inl (by norm_num [b, hx])
  have hf_eq : f = fun x ↦ (1 + b x) / 2 := funext fun x ↦ by dsimp [b]; ring
  have hξ_eq : highDegFourierWeight b = 4 * highDegFourierWeight f := by
    rw [hf_eq]; exact highDegFourierWeight_eq_four_mul_indicator
  have hexp_eq : cubeExpect b = 2 * cubeExpect f - 1 := by
    have hfun : b = fun x ↦ (2 : ℝ) * f x - (fun _ ↦ (1 : ℝ)) x := rfl
    rw [hfun, cubeExpect_sub, cubeExpect_smul, cubeExpect_const]
  have hcoeff_eq : |fourierCoeff b {k}| = 2 * |fourierCoeff f {k}| := by
    have hfun : b = fun x ↦ (2 : ℝ) * f x - (fun _ ↦ (1 : ℝ)) x := rfl
    rw [hfun, fourierCoeff_sub, fourierCoeff_smul, fourierCoeff_const,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.singleton_nonempty k) h, sub_zero, abs_mul,
      abs_of_pos zero_lt_two]
  rw [hf_eq, noisyIndicatorMutualInfo_half_one_add_eq_noisyMutualInfo]
  exact hSam α hα b hb k (by rwa [hξ_eq]) (by rwa [hcoeff_eq, hexp_eq]) (by rwa [hξ_eq])
    (by rwa [hcoeff_eq, hexp_eq])

/-! ### Unconditional Base Cases and Hypothesis-Sharpness Witnesses -/

section BaseCasesAndSharpness

/-- **Unconditional Zero-Tail Base Case**: when a Boolean-valued function
$b : (\iota \to \mathrm{Bool}) \to \{-1, 1\}$ has vanishing high-degree Walsh–Fourier weight
$\xi(b) = 0$, the bound $I_\alpha(b) \le C_{\mathrm{BSC}}(\alpha)$ holds unconditionally for all
$\alpha \in \mathbb{R}$ under standard Lean axioms. -/
theorem noisyMutualInfo_le_bscCapacity_of_highDegFourierWeight_eq_zero
    {ι : Type*} [Fintype ι] (α : ℝ) {b : Ω[ι] → ℝ}
    (hb : IsBoolValued b) (hξ : highDegFourierWeight b = 0) :
    noisyMutualInfo α b ≤ bscCapacity α :=
  noisyMutualInfo_le_bscCapacity_of_hasFourierDegreeLE_one α hb
    (highDegFourierWeight_eq_zero_iff.mp hξ)

/-- **Exact Dictatorship Zero-Defect Witness**: on `Fin 2 → Bool`, the coordinate dictatorship
$b(x) = \sigma(x_0)$ satisfies $\xi(b) = 0$, $(1 - \widehat{b}(\{0\})) + |\mathbb{E}[b]| = 0$, and
attains equality $I_\alpha(b) = C_{\mathrm{BSC}}(\alpha)$. -/
theorem exists_highDegFourierWeight_eq_zero_and_dictator_defect_zero (α : ℝ) :
    ∃ b : Ω[Fin 2] → ℝ, IsBoolValued b ∧
      highDegFourierWeight b = 0 ∧
      (1 - fourierCoeff b {0}) + |cubeExpect b| = 0 ∧
      noisyMutualInfo α b = bscCapacity α := by
  let b : Ω[Fin 2] → ℝ := fun x ↦ σ (x 0)
  have hchar : b = walshChar ({0} : Finset (Fin 2)) :=
    funext fun x ↦ (walshChar_singleton 0 x).symm
  refine ⟨b, fun x ↦ boolSign_eq_one_or_neg_one (x 0), ?_, ?_, noisyMutualInfo_dictatorship α 0⟩
  · rw [highDegFourierWeight_eq_zero_iff]
    intro S hS
    have hne : ({0} : Finset (Fin 2)) ≠ S := by
      intro hEq; rw [← hEq, Finset.card_singleton] at hS; omega
    rw [hchar, fourierCoeff_walshChar]; simp [hne]
  · have hc0 : fourierCoeff b {0} = 1 := by rw [hchar, fourierCoeff_walshChar]; simp
    have hexp : cubeExpect b = 0 := by rw [hchar, cubeExpect_walshChar]; simp
    rw [hc0, hexp]; norm_num

/-- **Sharpness of the $\gamma \le e^{-1}$ Guard for $\gamma \ln(1 / \gamma)$**: on `Fin 2 → Bool`,
the parity function $b(x) = \sigma(x_0)\sigma(x_1)$ is Boolean-valued and balanced, yet for every
coordinate $k \in \mathrm{Fin}\,2$ and sign $s \in \{1, -1\}$ its dictatorship defect equals
$\gamma = 1 > e^{-1}$ while $\gamma \ln(1 / \gamma) = 0$. -/
theorem exists_boolValued_far_from_dictator_defect_gt_inv_exp_one :
    ∃ b : Ω[Fin 2] → ℝ, IsBoolValued b ∧ cubeExpect b = 0 ∧
      ∀ (k : Fin 2) (s : ℝ), (s = 1 ∨ s = -1) →
        (Real.exp 1)⁻¹ < (1 - s * fourierCoeff b {k}) + |cubeExpect b| ∧
          ((1 - s * fourierCoeff b {k}) + |cubeExpect b|) *
            Real.log (1 / ((1 - s * fourierCoeff b {k}) + |cubeExpect b|)) = 0 := by
  let b : Ω[Fin 2] → ℝ := walshChar Finset.univ
  have hb : IsBoolValued b := fun x ↦ walshChar_eq_one_or_neg_one Finset.univ x
  have hexp : cubeExpect b = 0 := by simp [b, cubeExpect_walshChar]
  refine ⟨b, hb, hexp, fun k s _ ↦ ?_⟩
  have hck : fourierCoeff b {k} = 0 := by
    have hne : (Finset.univ : Finset (Fin 2)) ≠ {k} := by
      intro hEq; have hcard := congr_arg Finset.card hEq; simp at hcard
    rw [fourierCoeff_walshChar]; simp [hne]
  rw [hck, hexp, mul_zero, sub_zero, abs_zero, add_zero]
  exact ⟨inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one), by simp⟩

/-- **Sharpness of the `IsBoolValued` Hypothesis in the Near-Dictatorship Regime**: for every
crossover probability $\alpha \in (0, 1/2)$, the non-Boolean function
$b(x) = (1 - 2\alpha)^{-1} \sigma(x_0)$ on `Fin 1 → Bool` has $\xi(b) = 0$ and $\mathbb{E}[b] = 0$,
yet satisfies $I_\alpha(b) = 1 > C_{\mathrm{BSC}}(\alpha)$. -/
theorem exists_not_isBoolValued_highDegFourierWeight_zero_gt_bscCapacity
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ b : Ω[Fin 1] → ℝ, ¬ IsBoolValued b ∧
      highDegFourierWeight b = 0 ∧
      cubeExpect b = 0 ∧
      bscCapacity α < noisyMutualInfo α b := by
  have hρ_pos : 0 < 1 - 2 * α := by linarith
  have hρ_lt1 : 1 - 2 * α < 1 := by linarith
  let b : Ω[Fin 1] → ℝ := fun x ↦ (1 - 2 * α)⁻¹ * σ (x 0)
  have hchar : b = fun x ↦ (1 - 2 * α)⁻¹ * walshChar ({0} : Finset (Fin 1)) x :=
    funext fun x ↦ by simp [b]
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro hb
    have hgt1 : 1 < (1 - 2 * α)⁻¹ := one_lt_inv_iff₀.mpr ⟨hρ_pos, hρ_lt1⟩
    rcases hb (fun _ ↦ false) with h1 | hm1
    · simp only [b, boolSign_false, mul_one] at h1; linarith
    · simp only [b, boolSign_false, mul_one] at hm1; linarith
  · rw [highDegFourierWeight_eq_zero_iff]
    intro S hS; exact absurd (S.card_le_univ.trans (by simp)) (not_le.mpr hS)
  · rw [hchar, cubeExpect_smul, cubeExpect_walshChar]; simp
  · have hexp : cubeExpect b = 0 := by rw [hchar, cubeExpect_smul, cubeExpect_walshChar]; simp
    have hop : ∀ y : Ω[Fin 1], bscNoiseOp α b y = σ (y 0) := fun y ↦ by
      rw [hchar, bscNoiseOp_smul, bscNoiseOp_walshChar, Finset.card_singleton, pow_one]
      dsimp only; rw [walshChar_singleton, inv_mul_cancel_left₀ hρ_pos.ne']
    have hpt : ∀ y : Ω[Fin 1],
        binaryEntropyBits ((1 + bscNoiseOp α b y) / 2) = 0 := fun y ↦ by
      rw [hop y]
      rcases boolSign_eq_one_or_neg_one (y 0) with h1 | hm1
      · rw [h1, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, binaryEntropyBits_one]
      · rw [hm1, show ((1 : ℝ) + -1) / 2 = 0 by norm_num, binaryEntropyBits_zero]
    have hMI : noisyMutualInfo α b = 1 := by
      rw [noisyMutualInfo_def, hexp, show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num,
        binaryEntropyBits_half]
      simp_rw [hpt, cubeExpect_const, sub_zero]
    rw [hMI, bscCapacity_def]
    linarith [binaryEntropyBits_pos hα0 (by linarith : α < 1)]

end BaseCasesAndSharpness

end PaperLib.BooleanFunction
