module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Dyadic Box Coordinates and Hyperbolic Kernel Estimates

This module supplies the integral-free dyadic coordinates and discrete kernel estimates used by
`PaperLib.Analysis.CoronaCauchyBeltrami.DyadicSplitting`:

1. Dyadic level `Complex.dyadicLevel`, angular coordinate `Complex.unitAngle`, box center
   `Complex.dkCenter`, and box-center kernel `Complex.dyadicKernel`.
2. Point-to-center (`Complex.point_to_center_error`) and parent-child
   (`Complex.kernel_parent_diff_le`) kernel difference estimates.
3. Uniform discrete Carleson-type sum bound (`Complex.total_dyadic_sum_le`) via finite
   telescoping and a geometric series.
-/

@[expose] public section

open Set Metric Filter
open scoped ComplexConjugate Topology

namespace Complex

section DyadicCoordinatesAndGeometry

lemma exists_pow_half_lt {h : ℝ} (hh : 0 < h) :
    ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) < h := by
  have ht : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact h1.comp (tendsto_add_atTop_nat 1)
  exact (ht.eventually (gt_mem_nhds hh)).exists

/-- Dyadic scale $m \ge 1$ associated to a radial height $h \in (0, 1/2]$, satisfying
$(1/2)^{m+1} < h \le (1/2)^m$. -/
noncomputable def dyadicLevel (h : ℝ) : ℕ :=
  if hh : 0 < h then Nat.find (exists_pow_half_lt hh) else 1

lemma dyadicLevel_spec {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    1 ≤ dyadicLevel h ∧ (1 / 2 : ℝ) ^ (dyadicLevel h + 1) < h ∧
      h ≤ (1 / 2 : ℝ) ^ (dyadicLevel h) := by
  have heq : dyadicLevel h = Nat.find (exists_pow_half_lt hh0) := by
    simp only [dyadicLevel, hh0, ↓reduceDIte]
  rw [heq]
  set m := Nat.find (exists_pow_half_lt hh0)
  have hlt : (1 / 2 : ℝ) ^ (m + 1) < h := Nat.find_spec (exists_pow_half_lt hh0)
  have hm_ne : m ≠ 0 := by
    intro h0; rw [h0, zero_add, pow_one] at hlt; linarith
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
  have hmin : ¬ (1 / 2 : ℝ) ^ ((m - 1) + 1) < h :=
    Nat.find_min (exists_pow_half_lt hh0) (Nat.sub_lt hm1 zero_lt_one)
  rw [Nat.sub_add_cancel hm1] at hmin
  exact ⟨hm1, hlt, le_of_not_gt hmin⟩

/-- Normalized angle in $[0, 1)$ parametrizing the argument of $z \in \mathbb{C}$ via
$z = -\|z\| e^{2\pi i\,\mathrm{unitAngle}(z)}$. -/
noncomputable def unitAngle (z : ℂ) : ℝ :=
  if Complex.arg z = Real.pi then 0 else (Complex.arg z + Real.pi) / (2 * Real.pi)

lemma unitAngle_mem_Ico (z : ℂ) :
    0 ≤ unitAngle z ∧ unitAngle z < 1 := by
  dsimp only [unitAngle]
  split_ifs with hpi
  · exact ⟨le_rfl, zero_lt_one⟩
  · have hgt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
    have hlt : Complex.arg z < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi z) hpi
    have h2pi : 0 < 2 * Real.pi := by positivity
    exact ⟨div_nonneg (by linarith) h2pi.le, (div_lt_one h2pi).mpr (by linarith)⟩

lemma eq_neg_norm_mul_exp_unitAngle (z : ℂ) :
    z = -((‖z‖ : ℂ) * Complex.exp (((2 * Real.pi * unitAngle z : ℝ) : ℂ) * Complex.I)) := by
  have hp := (Complex.norm_mul_exp_arg_mul_I z).symm
  dsimp only [unitAngle]
  split_ifs with hpi
  · rw [hp, hpi, Complex.exp_pi_mul_I]
    simp
  · have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hval : 2 * Real.pi * ((Complex.arg z + Real.pi) / (2 * Real.pi)) =
        Complex.arg z + Real.pi := mul_div_cancel₀ _ h2pi
    rw [hval]
    have hexp : Complex.exp (((Complex.arg z + Real.pi : ℝ) : ℂ) * Complex.I) =
        -Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [hexp, mul_neg, neg_neg, ← hp]

lemma dk_norm_polar_sub_le {r₁ r₂ t₁ t₂ : ℝ} (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1) :
    ‖-((r₁ : ℂ) * Complex.exp (((2 * Real.pi * t₁ : ℝ) : ℂ) * Complex.I)) -
      (-((r₂ : ℂ) * Complex.exp (((2 * Real.pi * t₂ : ℝ) : ℂ) * Complex.I)))‖ ≤
      |r₁ - r₂| + 2 * Real.pi * |t₁ - t₂| := by
  have heq : -((r₁ : ℂ) * Complex.exp (((2 * Real.pi * t₁ : ℝ) : ℂ) * Complex.I)) -
      (-((r₂ : ℂ) * Complex.exp (((2 * Real.pi * t₂ : ℝ) : ℂ) * Complex.I))) =
      -(((r₁ - r₂ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * t₁ : ℝ) : ℂ) * Complex.I) +
        (r₂ : ℂ) * Complex.exp (((2 * Real.pi * t₂ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((2 * Real.pi * (t₁ - t₂) : ℝ) : ℂ)) - 1)) := by
    have hexp : Complex.exp (((2 * Real.pi * t₂ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ((2 * Real.pi * (t₁ - t₂) : ℝ) : ℂ)) =
        Complex.exp (((2 * Real.pi * t₁ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hmul : (r₂ : ℂ) * Complex.exp (((2 * Real.pi * t₂ : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((2 * Real.pi * (t₁ - t₂) : ℝ) : ℂ)) - 1) =
        (r₂ : ℂ) * Complex.exp (((2 * Real.pi * t₁ : ℝ) : ℂ) * Complex.I) -
          (r₂ : ℂ) * Complex.exp (((2 * Real.pi * t₂ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_sub, mul_one, mul_assoc, hexp]
    rw [hmul, Complex.ofReal_sub]
    ring
  rw [heq, norm_neg]
  have hexp1 : ‖Complex.exp (((2 * Real.pi * t₁ : ℝ) : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have hexp2 : ‖Complex.exp (((2 * Real.pi * t₂ : ℝ) : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have hdiff : ‖Complex.exp (Complex.I * ((2 * Real.pi * (t₁ - t₂) : ℝ) : ℂ)) - 1‖ ≤
      2 * Real.pi * |t₁ - t₂| := by
    have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (t₁ - t₂))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
    exact h1
  calc ‖((r₁ - r₂ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * t₁ : ℝ) : ℂ) * Complex.I) +
          (r₂ : ℂ) * Complex.exp (((2 * Real.pi * t₂ : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (Complex.I * ((2 * Real.pi * (t₁ - t₂) : ℝ) : ℂ)) - 1)‖
      ≤ ‖((r₁ - r₂ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * t₁ : ℝ) : ℂ) * Complex.I)‖ +
          ‖(r₂ : ℂ) * Complex.exp (((2 * Real.pi * t₂ : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (Complex.I * ((2 * Real.pi * (t₁ - t₂) : ℝ) : ℂ)) - 1)‖ :=
        norm_add_le _ _
    _ = |r₁ - r₂| + r₂ *
          ‖Complex.exp (Complex.I * ((2 * Real.pi * (t₁ - t₂) : ℝ) : ℂ)) - 1‖ := by
        rw [norm_mul, norm_mul, norm_mul, hexp1, hexp2, mul_one, mul_one,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_of_nonneg hr₂0]
    _ ≤ |r₁ - r₂| + 1 * (2 * Real.pi * |t₁ - t₂|) :=
        add_le_add le_rfl (mul_le_mul hr₂1 hdiff (norm_nonneg _) zero_le_one)
    _ = |r₁ - r₂| + 2 * Real.pi * |t₁ - t₂| := by ring

/-- Center of the dyadic Carleson box at level $m \ge 1$ and angular index $k$. -/
noncomputable def dkCenter (m k : ℕ) : ℂ :=
  -(((1 - (1 / 2 : ℝ) ^ m : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * (((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ m) : ℝ) : ℂ) * Complex.I))

private lemma norm_dyadicCenter {m k : ℕ} (hm : 1 ≤ m) :
    ‖dkCenter m k‖ = 1 - (1 / 2 : ℝ) ^ m := by
  have hle : (1 / 2 : ℝ) ^ m ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_eq (pow_one _)
  dsimp only [dkCenter]
  rw [norm_neg, norm_mul, Complex.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I,
    mul_one]

private lemma norm_dyadicCenter_lt_one {m k : ℕ} (hm : 1 ≤ m) :
    ‖dkCenter m k‖ < 1 := by
  rw [norm_dyadicCenter hm]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  linarith

/-- Poisson-type kernel $(1 - \|w\|^2)/|1 - \bar{w} c_{m,k}|^2$ centered at the dyadic box
center `dkCenter m k`. -/
noncomputable def dyadicKernel (w : ℂ) (m k : ℕ) : ℝ :=
  (1 - ‖w‖ ^ 2) / ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 2

lemma norm_one_sub_conj_mul_dyadicCenter_ge {w : ℂ} (hw : ‖w‖ < 1) {m k : ℕ}
    (hm : 1 ≤ m) :
    max (1 - ‖w‖) ((1 / 2 : ℝ) ^ m) ≤ ‖1 - starRingEnd ℂ w * dkCenter m k‖ := by
  have hc : ‖dkCenter m k‖ = 1 - (1 / 2 : ℝ) ^ m := norm_dyadicCenter hm
  have htri : 1 - ‖w‖ * ‖dkCenter m k‖ ≤ ‖1 - starRingEnd ℂ w * dkCenter m k‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w * dkCenter m k)
    rw [norm_one, norm_mul, norm_conj] at h1
    exact h1
  refine max_le ?_ ?_
  · have hc1 : ‖dkCenter m k‖ ≤ 1 := (norm_dyadicCenter_lt_one hm).le
    nlinarith [norm_nonneg w]
  · rw [hc] at htri
    have hpow_le : (1 / 2 : ℝ) ^ m ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [norm_nonneg w]

private lemma norm_one_sub_conj_mul_dyadicCenter_pos {w : ℂ} (hw : ‖w‖ < 1) {m k : ℕ}
    (hm : 1 ≤ m) :
    0 < ‖1 - starRingEnd ℂ w * dkCenter m k‖ :=
  lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m)
    ((le_max_right _ _).trans (norm_one_sub_conj_mul_dyadicCenter_ge hw hm))

private lemma abs_inv_sq_sub_inv_sq_le {A B δ cA cB : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hdiff : |A - B| ≤ δ) (hA_ge : cA * B ≤ A) (hAB_le : A + B ≤ cB * B)
    (hcA : 0 < cA) :
    |1 / A ^ 2 - 1 / B ^ 2| ≤ (cB / cA ^ 2) * (δ / B ^ 3) := by
  have hid : 1 / A ^ 2 - 1 / B ^ 2 = (B - A) * (A + B) / (A ^ 2 * B ^ 2) := by
    field_simp [hA.ne', hB.ne']; ring
  rw [hid, abs_div, abs_mul, abs_sub_comm, abs_of_pos (by positivity : 0 < A + B),
    abs_of_pos (by positivity : 0 < A ^ 2 * B ^ 2)]
  have hnum : |A - B| * (A + B) ≤ δ * (cB * B) :=
    mul_le_mul hdiff hAB_le (by positivity) (abs_nonneg _ |>.trans hdiff)
  have hden : (cA * B) ^ 2 * B ^ 2 ≤ A ^ 2 * B ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA_ge 2) (sq_nonneg B)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hdiff
  have hcB : 0 ≤ cB := by nlinarith
  calc |A - B| * (A + B) / (A ^ 2 * B ^ 2)
      ≤ (δ * (cB * B)) / ((cA * B) ^ 2 * B ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (cB / cA ^ 2) * (δ / B ^ 3) := by field_simp [hcA.ne', hB.ne']

/-- Point-to-center approximation error for a point `z` in dyadic box `(m, k)`. -/
lemma point_to_center_error {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1)
    {m k : ℕ} (hm : 1 ≤ m)
    (hh_gt : (1 / 2 : ℝ) ^ (m + 1) < 1 - ‖z‖)
    (hh_le : 1 - ‖z‖ ≤ (1 / 2 : ℝ) ^ m)
    (ht_lo : (k : ℝ) * (1 / 2 : ℝ) ^ m ≤ unitAngle z)
    (ht_hi : unitAngle z < ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ m) :
    |(1 - TauCeti.pseudoHyperbolicExpr w z ^ 2) - dyadicKernel w m k * (1 - ‖z‖ ^ 2)| ≤
      7776 * ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
        ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3) := by
  set s : ℝ := (1 / 2 : ℝ) ^ m
  have hs_pos : 0 < s := by positivity
  have hz_dist : ‖z - dkCenter m k‖ ≤ 4 * s := by
    have hc_nonneg : 0 ≤ 1 - s := by
      have : s ≤ 1 / 2 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_eq (pow_one _)
      linarith
    have hc_le1 : 1 - s ≤ 1 := by linarith
    calc ‖z - dkCenter m k‖
        = ‖-((‖z‖ : ℂ) * Complex.exp (((2 * Real.pi * unitAngle z : ℝ) : ℂ) * Complex.I)) -
            (-(((1 - s : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (((k : ℝ) + 1 / 2) * s) : ℝ) : ℂ) * Complex.I)))‖ := by
          rw [← eq_neg_norm_mul_exp_unitAngle z]; rfl
      _ ≤ |‖z‖ - (1 - s)| + 2 * Real.pi * |unitAngle z - ((k : ℝ) + 1 / 2) * s| :=
          dk_norm_polar_sub_le hc_nonneg hc_le1
      _ ≤ (1 / 2) * s + 2 * Real.pi * ((1 / 2) * s) := by
          have h1 : |‖z‖ - (1 - s)| ≤ (1 / 2) * s := by
            rw [abs_le]
            have hhalf : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2) * s := by
              rw [pow_succ]; ring
            rw [hhalf] at hh_gt
            constructor <;> linarith
          have h2 : |unitAngle z - ((k : ℝ) + 1 / 2) * s| ≤ (1 / 2) * s := by
            rw [abs_le]; constructor <;> linarith
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ 4 * s := by nlinarith [Real.pi_lt_d2]
  set A : ℝ := ‖1 - starRingEnd ℂ w * z‖
  set B : ℝ := ‖1 - starRingEnd ℂ w * dkCenter m k‖
  have hA_pos : 0 < A :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le hw
  have hB_pos : 0 < B := norm_one_sub_conj_mul_dyadicCenter_pos hw hm
  have hB_ge_s : s ≤ B := (le_max_right _ _).trans (norm_one_sub_conj_mul_dyadicCenter_ge hw hm)
  have hA_ge_half_s : (1 / 2) * s ≤ A := by
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w * z)
    rw [norm_one, norm_mul, norm_conj] at htri
    have hhalf : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2) * s := by rw [pow_succ]; ring
    rw [hhalf] at hh_gt
    nlinarith [norm_nonneg w, norm_nonneg z]
  have hAB_diff : |A - B| ≤ 4 * s := by
    calc |A - B|
        ≤ ‖(1 - starRingEnd ℂ w * z) - (1 - starRingEnd ℂ w * dkCenter m k)‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖starRingEnd ℂ w * (dkCenter m k - z)‖ := by congr 1; ring
      _ = ‖w‖ * ‖z - dkCenter m k‖ := by rw [norm_mul, norm_conj, norm_sub_rev]
      _ ≤ 1 * (4 * s) := mul_le_mul hw.le hz_dist (norm_nonneg _) zero_le_one
      _ = 4 * s := one_mul _
  have hA_ge_B9 : (1 / 9 : ℝ) * B ≤ A := by
    have h1 : B - A ≤ 4 * s := by linarith [(abs_le.mp hAB_diff).1]
    linarith
  have hAB_le_6B : A + B ≤ 6 * B := by
    have h1 : A - B ≤ 4 * s := (abs_le.mp hAB_diff).2
    linarith
  have hinv := abs_inv_sq_sub_inv_sq_le hA_pos hB_pos hAB_diff hA_ge_B9 hAB_le_6B (by norm_num)
  rw [TauCeti.one_sub_pseudoHyperbolicExpr_sq hw hz]
  dsimp only [dyadicKernel]
  have hA_eq : ‖1 - starRingEnd ℂ z * w‖ = A := by
    dsimp only [A]
    rw [← norm_conj, map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      mul_comm]
  rw [hA_eq]
  have hfac : (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / A ^ 2 -
      (1 - ‖w‖ ^ 2) / B ^ 2 * (1 - ‖z‖ ^ 2) =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) * (1 / A ^ 2 - 1 / B ^ 2) := by ring
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz
  have h1w_le : 1 - ‖w‖ ^ 2 ≤ 2 * (1 - ‖w‖) := by nlinarith [norm_nonneg w]
  have h1z_le : 1 - ‖z‖ ^ 2 ≤ 2 * s := by nlinarith [norm_nonneg z]
  rw [hfac, abs_mul, abs_of_pos (mul_pos h1w_pos h1z_pos)]
  calc (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) * |1 / A ^ 2 - 1 / B ^ 2|
      ≤ (2 * (1 - ‖w‖) * (2 * s)) * ((6 / (1 / 9 : ℝ) ^ 2) * (4 * s / B ^ 3)) :=
        mul_le_mul (mul_le_mul h1w_le h1z_le h1z_pos.le (by positivity)) hinv (abs_nonneg _)
          (by positivity)
    _ = 7776 * ((1 - ‖w‖) * s ^ 2 / B ^ 3) := by ring

/-- Parent-child kernel difference bound for `m ≥ 2`. -/
lemma kernel_parent_diff_le {w : ℂ} (hw : ‖w‖ < 1) {m k : ℕ} (hm : 2 ≤ m) :
    |dyadicKernel w m k - dyadicKernel w (m - 1) (k / 2)| ≤
      1000 * ((1 - ‖w‖) * (1 / 2 : ℝ) ^ m /
        ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3) := by
  have hm1 : 1 ≤ m := by omega
  have hmp1 : 1 ≤ m - 1 := by omega
  set s : ℝ := (1 / 2 : ℝ) ^ m
  have hs_pos : 0 < s := by positivity
  have hsp : (1 / 2 : ℝ) ^ (m - 1) = 2 * s := by
    have : m = (m - 1) + 1 := by omega
    conv_rhs => rw [show s = (1 / 2 : ℝ) ^ m from rfl, this, pow_succ]
    ring
  have hdist : ‖dkCenter m k - dkCenter (m - 1) (k / 2)‖ ≤ 5 * s := by
    have hcr_nn : 0 ≤ 1 - 2 * s := by
      have : (1 / 2 : ℝ) ^ (m - 1) ≤ 1 / 2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmp1).trans_eq (pow_one _)
      linarith
    have hcr_le1 : 1 - 2 * s ≤ 1 := by linarith
    have hangle : |((k : ℝ) + 1 / 2) * s - (((k / 2 : ℕ) : ℝ) + 1 / 2) * (2 * s)| ≤
        (1 / 2) * s := by
      have hdiv : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
      rcases hdiv with h | h
      · have hk : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast h
        rw [hk, show (2 * ((k / 2 : ℕ) : ℝ) + 1 / 2) * s - (((k / 2 : ℕ) : ℝ) + 1 / 2) * (2 * s) =
          -((1 / 2) * s) by ring, abs_neg, abs_of_pos (by positivity)]
      · have hk : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h
        rw [hk, show (2 * ((k / 2 : ℕ) : ℝ) + 1 + 1 / 2) * s -
          (((k / 2 : ℕ) : ℝ) + 1 / 2) * (2 * s) = (1 / 2) * s by ring, abs_of_pos (by positivity)]
    calc ‖dkCenter m k - dkCenter (m - 1) (k / 2)‖
        = ‖-(((1 - s : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (((k : ℝ) + 1 / 2) * s) : ℝ) : ℂ) * Complex.I)) -
            (-(((1 - 2 * s : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ((((k / 2 : ℕ) : ℝ) + 1 / 2) * (2 * s)) : ℝ) : ℂ) *
                Complex.I)))‖ := by
          dsimp only [dkCenter]; rw [hsp]
      _ ≤ |(1 - s) - (1 - 2 * s)| +
            2 * Real.pi * |((k : ℝ) + 1 / 2) * s - (((k / 2 : ℕ) : ℝ) + 1 / 2) * (2 * s)| :=
          dk_norm_polar_sub_le hcr_nn hcr_le1
      _ ≤ s + 2 * Real.pi * ((1 / 2) * s) := by
          rw [show (1 - s) - (1 - 2 * s) = s by ring, abs_of_pos hs_pos]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hangle (by positivity))
      _ ≤ 5 * s := by nlinarith [Real.pi_lt_d2]
  set B : ℝ := ‖1 - starRingEnd ℂ w * dkCenter m k‖
  set B' : ℝ := ‖1 - starRingEnd ℂ w * dkCenter (m - 1) (k / 2)‖
  have hB_pos : 0 < B := norm_one_sub_conj_mul_dyadicCenter_pos hw hm1
  have hB'_pos : 0 < B' := norm_one_sub_conj_mul_dyadicCenter_pos hw hmp1
  have hB_ge_s : s ≤ B := (le_max_right _ _).trans (norm_one_sub_conj_mul_dyadicCenter_ge hw hm1)
  have hB'_ge_2s : 2 * s ≤ B' := by
    rw [← hsp]
    exact (le_max_right _ _).trans (norm_one_sub_conj_mul_dyadicCenter_ge hw hmp1)
  have hdiff : |B' - B| ≤ 5 * s := by
    calc |B' - B|
        ≤ ‖(1 - starRingEnd ℂ w * dkCenter (m - 1) (k / 2)) -
            (1 - starRingEnd ℂ w * dkCenter m k)‖ := abs_norm_sub_norm_le _ _
      _ = ‖starRingEnd ℂ w * (dkCenter m k - dkCenter (m - 1) (k / 2))‖ := by
          congr 1; ring
      _ = ‖w‖ * ‖dkCenter m k - dkCenter (m - 1) (k / 2)‖ := by rw [norm_mul, norm_conj]
      _ ≤ 1 * (5 * s) := mul_le_mul hw.le hdist (norm_nonneg _) zero_le_one
      _ = 5 * s := one_mul _
  have hB'_ge : (2 / 7 : ℝ) * B ≤ B' := by
    have h1 : B - B' ≤ 5 * s := by linarith [(abs_le.mp hdiff).1]
    linarith
  have hBB'_le : B' + B ≤ 7 * B := by
    have h1 : B' - B ≤ 5 * s := (abs_le.mp hdiff).2
    linarith
  have hinv := abs_inv_sq_sub_inv_sq_le hB'_pos hB_pos hdiff hB'_ge hBB'_le (by norm_num)
  dsimp only [dyadicKernel]
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw
  have h1w_le : 1 - ‖w‖ ^ 2 ≤ 2 * (1 - ‖w‖) := by nlinarith [norm_nonneg w]
  have hfac : (1 - ‖w‖ ^ 2) / B ^ 2 - (1 - ‖w‖ ^ 2) / B' ^ 2 =
      -((1 - ‖w‖ ^ 2) * (1 / B' ^ 2 - 1 / B ^ 2)) := by ring
  rw [hfac, abs_neg, abs_mul, abs_of_pos h1w_pos]
  calc (1 - ‖w‖ ^ 2) * |1 / B' ^ 2 - 1 / B ^ 2|
      ≤ (2 * (1 - ‖w‖)) * ((7 / (2 / 7 : ℝ) ^ 2) * (5 * s / B ^ 3)) :=
        mul_le_mul h1w_le hinv (abs_nonneg _) (by positivity)
    _ = (1715 / 2 : ℝ) * ((1 - ‖w‖) * s / B ^ 3) := by ring
    _ ≤ 1000 * ((1 - ‖w‖) * s / B ^ 3) := by
        have hnn : 0 ≤ (1 - ‖w‖) * s / B ^ 3 := by
          have : 0 < 1 - ‖w‖ := sub_pos.mpr hw; positivity
        nlinarith

end DyadicCoordinatesAndGeometry

section DyadicSumBounds

private def circDist (x y : ℝ) : ℝ := min |x - y| (1 - |x - y|)

private lemma circDist_nonneg {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    0 ≤ circDist x y := by
  dsimp only [circDist]
  exact le_min (abs_nonneg _)
    (by rw [sub_nonneg, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])

private lemma circDist_le_half (x y : ℝ) : circDist x y ≤ 1 / 2 := by
  dsimp only [circDist]
  rcases le_total |x - y| (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

private lemma two_mul_circDist_le_abs_sin_pi {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    2 * circDist x y ≤ |Real.sin (Real.pi * (x - y))| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs_lt : |x - y| < 1 := by
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hsin_eq : |Real.sin (Real.pi * (x - y))| = Real.sin (Real.pi * circDist x y) := by
    have h1 : |Real.sin (Real.pi * (x - y))| = |Real.sin (Real.pi * |x - y|)| := by
      rcases le_total 0 (x - y) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, abs_neg]
    rw [h1]
    rcases le_total |x - y| (1 / 2) with h | h
    · have hcd : circDist x y = |x - y| := min_eq_left (by linarith)
      rw [hcd, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))]
    · have hcd : circDist x y = 1 - |x - y| := min_eq_right (by linarith)
      rw [hcd]
      have hsym : Real.sin (Real.pi * |x - y|) = Real.sin (Real.pi * (1 - |x - y|)) := by
        rw [mul_sub, mul_one, Real.sin_pi_sub]
      rw [hsym, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))]
  rw [hsin_eq]
  have hcd_nn : 0 ≤ circDist x y := circDist_nonneg hx hy
  have hcd_le : circDist x y ≤ 1 / 2 := circDist_le_half x y
  have hjord := Real.mul_le_sin (x := Real.pi * circDist x y) (by positivity) (by nlinarith)
  have hcancel : 2 / Real.pi * (Real.pi * circDist x y) = 2 * circDist x y := by
    field_simp [hpi.ne']
  linarith

private lemma norm_one_sub_conj_mul_dyadicCenter_ge_circDist {w : ℂ}
    (hw_ge : 1 / 2 ≤ ‖w‖) (hw_lt : ‖w‖ < 1) {m k : ℕ} (hm : 1 ≤ m) (hk : k < 2 ^ m) :
    (1 / 3 : ℝ) * ((1 - ‖w‖) + (1 / 2 : ℝ) ^ m +
        circDist (((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ m) (unitAngle w)) ≤
      ‖1 - starRingEnd ℂ w * dkCenter m k‖ := by
  set s : ℝ := (1 / 2 : ℝ) ^ m
  set h : ℝ := 1 - ‖w‖
  set u : ℝ := ((k : ℝ) + 1 / 2) * s
  set tw : ℝ := unitAngle w
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_eq (pow_one _)
  have hh_pos : 0 < h := sub_pos.mpr hw_lt
  have hh_le : h ≤ 1 / 2 := by dsimp only [h]; linarith
  have hu_mem : u ∈ Ico (0 : ℝ) 1 := by
    constructor
    · positivity
    · have hk1 : (k : ℝ) + 1 / 2 < (2 : ℝ) ^ m := by
        have hk' : (k : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hk
        linarith
      have hmul : (2 : ℝ) ^ m * s = 1 := by
        dsimp only [s]; rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
      calc u < (2 : ℝ) ^ m * s := mul_lt_mul_of_pos_right hk1 hs_pos
        _ = 1 := hmul
  have htw_mem : tw ∈ Ico (0 : ℝ) 1 := unitAngle_mem_Ico w
  set r : ℝ := ‖w‖ * (1 - s)
  have hr_ge : 1 / 4 ≤ r := by dsimp only [r]; nlinarith
  have hprod : starRingEnd ℂ w * dkCenter m k =
      (r : ℂ) * Complex.exp (((2 * Real.pi * (u - tw) : ℝ) : ℂ) * Complex.I) := by
    have hcw : starRingEnd ℂ w =
        -((‖w‖ : ℂ) * Complex.exp (-(((2 * Real.pi * tw : ℝ) : ℂ) * Complex.I))) := by
      conv_lhs => rw [eq_neg_norm_mul_exp_unitAngle w]
      rw [map_neg, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg]
    rw [hcw]
    dsimp only [dkCenter, r]
    have hexp : Complex.exp (-(((2 * Real.pi * tw : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * (u - tw) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hmul : (-((‖w‖ : ℂ) * Complex.exp (-(((2 * Real.pi * tw : ℝ) : ℂ) * Complex.I)))) *
        (-(((1 - s : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I))) =
        ((‖w‖ : ℂ) * ((1 - s : ℝ) : ℂ)) *
          (Complex.exp (-(((2 * Real.pi * tw : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)) := by ring
    rw [hmul, hexp, ← Complex.ofReal_mul]
  have hnorm_sq : ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * (u - tw)) ^ 2 := by
    rw [hprod, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im, Complex.sub_im,
      Complex.one_im, Complex.mul_im, Complex.add_im, mul_zero, sub_zero, zero_mul, add_zero,
      mul_one, zero_sub, zero_add]
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * (u - tw))
    have hcos2 : Real.cos (2 * Real.pi * (u - tw)) =
        1 - 2 * Real.sin (Real.pi * (u - tw)) ^ 2 := by
      have h1 := Real.cos_two_mul' (Real.pi * (u - tw))
      have h2 := Real.sin_sq_add_cos_sq (Real.pi * (u - tw))
      rw [show 2 * Real.pi * (u - tw) = 2 * (Real.pi * (u - tw)) by ring, h1]
      linarith
    nlinarith
  have h1r_ge : (1 / 2) * (h + s) ≤ 1 - r := by
    dsimp only [r, h]; nlinarith
  have hsin_ge : 2 * circDist u tw ≤ |Real.sin (Real.pi * (u - tw))| :=
    two_mul_circDist_le_abs_sin_pi hu_mem htw_mem
  have hcd_nn : 0 ≤ circDist u tw := circDist_nonneg hu_mem htw_mem
  have hsin_sq : 4 * circDist u tw ^ 2 ≤ Real.sin (Real.pi * (u - tw)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsin_ge 2
    rw [sq_abs] at h1; linarith
  have hsq_lb : ((1 / 3 : ℝ) * (h + s + circDist u tw)) ^ 2 ≤
      ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 2 := by
    rw [hnorm_sq]
    have h1 : ((1 / 2) * (h + s)) ^ 2 ≤ (1 - r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1r_ge 2
    have h2 : 4 * circDist u tw ^ 2 ≤ 4 * r * Real.sin (Real.pi * (u - tw)) ^ 2 := by
      calc 4 * circDist u tw ^ 2
          = 4 * (1 / 4) * (4 * circDist u tw ^ 2) := by ring
        _ ≤ 4 * r * Real.sin (Real.pi * (u - tw)) ^ 2 :=
            mul_le_mul (by linarith) hsin_sq (by positivity) (by positivity)
    nlinarith
  have hnn_lhs : 0 ≤ (1 / 3 : ℝ) * (h + s + circDist u tw) := by positivity
  nlinarith [norm_nonneg (1 - starRingEnd ℂ w * dkCenter m k)]

private lemma sum_telescoping_inv_cube {a s : ℝ} (hs : 0 < s) (ha : s ≤ a) (N : ℕ) :
    ∑ j ∈ Finset.range N, s / (a + (j : ℝ) * s) ^ 3 ≤ 2 / a ^ 2 := by
  have ha_pos : 0 < a := hs.trans_le ha
  cases N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ N' =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have h0 : s / a ^ 3 ≤ 1 / a ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos ha_pos 3) (pow_pos ha_pos 2)]
      nlinarith
    have htail : ∑ j ∈ Finset.range N', s / (a + ((j + 1 : ℕ) : ℝ) * s) ^ 3 ≤ 1 / a ^ 2 := by
      have hstep : ∀ j : ℕ,
          s / (a + ((j + 1 : ℕ) : ℝ) * s) ^ 3 ≤
            1 / (a + (j : ℝ) * s) ^ 2 - 1 / (a + ((j + 1 : ℕ) : ℝ) * s) ^ 2 := by
        intro j
        set x : ℝ := a + ((j + 1 : ℕ) : ℝ) * s
        have hxs : a + (j : ℝ) * s = x - s := by dsimp only [x]; push_cast; ring
        have hx_gt : s < x := by
          dsimp only [x]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have hxs_pos : 0 < x - s := sub_pos.mpr hx_gt
        have hx_pos : 0 < x := hs.trans hx_gt
        rw [hxs, div_sub_div _ _ (pow_ne_zero 2 hxs_pos.ne') (pow_ne_zero 2 hx_pos.ne'),
          one_mul, mul_one, div_le_div_iff₀ (pow_pos hx_pos 3) (by positivity)]
        have hsq_le : (x - s) ^ 2 ≤ x ^ 2 := by nlinarith
        have hnum : s * x ≤ x ^ 2 - (x - s) ^ 2 := by nlinarith
        calc s * ((x - s) ^ 2 * x ^ 2)
            ≤ s * (x ^ 2 * x ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_le (sq_nonneg x)) hs.le
          _ = (s * x) * x ^ 3 := by ring
          _ ≤ (x ^ 2 - (x - s) ^ 2) * x ^ 3 :=
              mul_le_mul_of_nonneg_right hnum (pow_nonneg hx_pos.le 3)
      calc ∑ j ∈ Finset.range N', s / (a + ((j + 1 : ℕ) : ℝ) * s) ^ 3
          ≤ ∑ j ∈ Finset.range N',
              (1 / (a + (j : ℝ) * s) ^ 2 - 1 / (a + ((j + 1 : ℕ) : ℝ) * s) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hstep j
        _ = 1 / (a + (0 : ℕ) * s) ^ 2 - 1 / (a + (N' : ℝ) * s) ^ 2 :=
            Finset.sum_range_sub' (fun j : ℕ ↦ 1 / (a + (j : ℝ) * s) ^ 2) N'
        _ ≤ 1 / a ^ 2 := by
            simp only [Nat.cast_zero, zero_mul, add_zero]
            have : 0 ≤ 1 / (a + (N' : ℝ) * s) ^ 2 := by positivity
            linarith
    calc ∑ k ∈ Finset.range N', s / (a + ((k + 1 : ℕ) : ℝ) * s) ^ 3 + s / a ^ 3
        ≤ 1 / a ^ 2 + 1 / a ^ 2 := add_le_add htail h0
      _ = 2 / a ^ 2 := by ring

private lemma circDist_shift_eval {N k₀ r : ℕ} {s tw : ℝ}
    (hk₀_lt : k₀ < N) (hr : r < N) (hNs : (N : ℝ) * s = 1) :
    let u := ((((k₀ + r) % N : ℕ) : ℝ) * s + (1 / 2) * s)
    let δ := ((r : ℝ) + 1 / 2) * s - (tw - (k₀ : ℝ) * s)
    (0 ≤ δ ∧ δ ≤ 1 / 2 → circDist u tw = δ) ∧
      (1 / 2 ≤ δ ∧ δ ≤ 1 → circDist u tw = 1 - δ) := by
  dsimp only
  set u := ((((k₀ + r) % N : ℕ) : ℝ) * s + (1 / 2) * s)
  set δ := ((r : ℝ) + 1 / 2) * s - (tw - (k₀ : ℝ) * s)
  have hdiff : u - tw = δ ∨ u - tw = δ - 1 := by
    by_cases hlt : k₀ + r < N
    · left
      dsimp only [u, δ]
      rw [Nat.mod_eq_of_lt hlt]; push_cast; ring
    · right
      have hmod : (k₀ + r) % N = k₀ + r - N := by
        have hlt2 : k₀ + r - N < N := by omega
        have heq : k₀ + r = (k₀ + r - N) + N := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      have hcast : ((k₀ + r - N : ℕ) : ℝ) = (k₀ : ℝ) + (r : ℝ) - (N : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      dsimp only [u, δ]
      rw [hmod, hcast]
      linear_combination -hNs
  constructor
  · rintro ⟨h0, hhalf⟩
    dsimp only [circDist]
    rcases hdiff with h1 | h1
    · rw [h1, abs_of_nonneg h0, min_eq_left (by linarith)]
    · rw [h1, abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring
  · rintro ⟨hhalf, h1le⟩
    dsimp only [circDist]
    rcases hdiff with h1 | h1
    · rw [h1, abs_of_nonneg (by linarith), min_eq_right (by linarith)]
    · rw [h1, abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring

private lemma sum_circDist_inv_cube_le {a s tw : ℝ} {N half : ℕ}
    (hs_pos : 0 < s) (ha_ge : s ≤ a) (htw_mem : tw ∈ Ico (0 : ℝ) 1)
    (hN_eq : N = 2 * half) (hhalf_pos : 0 < half) (hNs : (N : ℝ) * s = 1) :
    ∑ k ∈ Finset.range N, s / (a + circDist (((k : ℝ) + 1 / 2) * s) tw) ^ 3 ≤ 6 / a ^ 2 := by
  have ha_pos : 0 < a := hs_pos.trans_le ha_ge
  have hN_pos : 0 < N := by omega
  have htw_nn : 0 ≤ tw := htw_mem.1
  let k₀ : ℕ := Nat.floor (tw * (N : ℝ))
  have hk₀_lt : k₀ < N := by
    refine (Nat.floor_lt (mul_nonneg htw_nn (Nat.cast_nonneg N))).mpr ?_
    have : tw * (N : ℝ) < 1 * (N : ℝ) :=
      mul_lt_mul_of_pos_right htw_mem.2 (by exact_mod_cast hN_pos)
    linarith
  have hk₀_lo : (k₀ : ℝ) * s ≤ tw := by
    have h1 := Nat.floor_le (mul_nonneg htw_nn (Nat.cast_nonneg N))
    calc (k₀ : ℝ) * s ≤ (tw * (N : ℝ)) * s := mul_le_mul_of_nonneg_right h1 hs_pos.le
      _ = tw * ((N : ℝ) * s) := by ring
      _ = tw := by rw [hNs, mul_one]
  have hk₀_hi : tw < ((k₀ : ℝ) + 1) * s := by
    have h1 := Nat.lt_floor_add_one (tw * (N : ℝ))
    calc tw = tw * ((N : ℝ) * s) := by rw [hNs, mul_one]
      _ = (tw * (N : ℝ)) * s := by ring
      _ < ((k₀ : ℝ) + 1) * s := mul_lt_mul_of_pos_right h1 hs_pos
  have hbij : ∑ k ∈ Finset.range N,
        s / (a + circDist (((k : ℝ) + 1 / 2) * s) tw) ^ 3 =
      ∑ r ∈ Finset.range N,
        s / (a + circDist ((((k₀ + r) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3 := by
    refine (Finset.sum_bij (fun r _ ↦ (k₀ + r) % N)
      (fun r _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hN_pos))
      ?_ ?_ ?_).symm
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < N := Finset.mem_range.mp hr₁
      have h2 : r₂ < N := Finset.mem_range.mp hr₂
      have hmod1 : (k₀ + r₁) % N = if k₀ + r₁ < N then k₀ + r₁ else k₀ + r₁ - N := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have heq1 : k₀ + r₁ = (k₀ + r₁ - N) + N := by omega
          conv_lhs => rw [heq1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (k₀ + r₂) % N = if k₀ + r₂ < N then k₀ + r₂ else k₀ + r₂ - N := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have heq2 : k₀ + r₂ = (k₀ + r₂ - N) + N := by omega
          conv_lhs => rw [heq2]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod1, hmod2] at heq
      split_ifs at heq <;> omega
    · intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      refine ⟨(k + N - k₀) % N, Finset.mem_range.mpr (Nat.mod_lt _ hN_pos), ?_⟩
      by_cases hle : k₀ ≤ k
      · have h1 : (k + N - k₀) % N = k - k₀ := by
          have heq1 : k + N - k₀ = (k - k₀) + N := by omega
          rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show k₀ + (k - k₀) = k by omega, Nat.mod_eq_of_lt hk_lt]
      · have h1 : (k + N - k₀) % N = k + N - k₀ := Nat.mod_eq_of_lt (by omega)
        rw [h1, show k₀ + (k + N - k₀) = k + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hk_lt]
    · intro r _
      rw [show ((((k₀ + r) % N : ℕ) : ℝ) + 1 / 2) * s =
        (((k₀ + r) % N : ℕ) : ℝ) * s + (1 / 2) * s by ring]
  rw [hbij]
  have hsplit : ∑ r ∈ Finset.range N,
        s / (a + circDist ((((k₀ + r) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3 =
      (∑ r ∈ Finset.range half,
        s / (a + circDist ((((k₀ + r) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3) +
      (∑ r ∈ Finset.range half,
        s / (a + circDist ((((k₀ + (half + r)) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3) := by
    rw [hN_eq, two_mul, Finset.sum_range_add]
  rw [hsplit]
  have hhalf_s : (half : ℝ) * s = 1 / 2 := by
    have hcast : (N : ℝ) = 2 * (half : ℝ) := by exact_mod_cast hN_eq
    rw [hcast] at hNs; linarith
  have hsingle : ∀ r : ℕ,
      s / (a + circDist ((((k₀ + r) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3 ≤ 1 / a ^ 2 := by
    intro r
    have hu_mem : (((k₀ + r) % N : ℕ) : ℝ) * s + (1 / 2) * s ∈ Ico (0 : ℝ) 1 := by
      have hlt := Nat.mod_lt (k₀ + r) hN_pos
      constructor
      · positivity
      · have hk' : (((k₀ + r) % N : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hlt
        nlinarith
    have hcd_nn := circDist_nonneg hu_mem htw_mem
    have h1 : s / (a + circDist ((((k₀ + r) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3 ≤
        s / a ^ 3 :=
      div_le_div_of_nonneg_left hs_pos.le (pow_pos ha_pos 3)
        (pow_le_pow_left₀ ha_pos.le (by linarith) 3)
    have h2 : s / a ^ 3 ≤ 1 / a ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos ha_pos 3) (pow_pos ha_pos 2)]
      nlinarith
    exact h1.trans h2
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hhalf_pos.ne'
  have hfirst : ∑ r ∈ Finset.range half,
      s / (a + circDist ((((k₀ + r) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3 ≤ 3 / a ^ 2 := by
    rw [hp, Finset.sum_range_succ']
    have htail : ∑ j ∈ Finset.range p,
        s / (a + circDist ((((k₀ + (j + 1)) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3 ≤
          2 / a ^ 2 := by
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (sum_telescoping_inv_cube hs_pos ha_ge p)
      have hjp : j < p := Finset.mem_range.mp hj
      have hr_lt : j + 1 < N := by omega
      have hδ_lo : (j : ℝ) * s ≤ (((j + 1 : ℕ) : ℝ) + 1 / 2) * s - (tw - (k₀ : ℝ) * s) := by
        push_cast; nlinarith
      have hδ_hi : (((j + 1 : ℕ) : ℝ) + 1 / 2) * s - (tw - (k₀ : ℝ) * s) ≤ 1 / 2 := by
        have hj1 : ((j + 1 : ℕ) : ℝ) + 1 ≤ (half : ℝ) := by
          rw [hp]; exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hjp)
        nlinarith
      have hcd_val := (circDist_shift_eval hk₀_lt hr_lt hNs).1
        ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j], hδ_hi⟩
      rw [hcd_val]
      exact div_le_div_of_nonneg_left hs_pos.le (pow_pos (by positivity) 3)
        (pow_le_pow_left₀ (by positivity) (by linarith) 3)
    calc ∑ k ∈ Finset.range p,
            s / (a + circDist ((((k₀ + (k + 1)) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3 +
          s / (a + circDist ((((k₀ + 0) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3
        ≤ 2 / a ^ 2 + 1 / a ^ 2 := add_le_add htail (hsingle 0)
      _ = 3 / a ^ 2 := by ring
  have hsecond : ∑ r ∈ Finset.range half,
      s / (a + circDist ((((k₀ + (half + r)) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3 ≤
        3 / a ^ 2 := by
    rw [show Finset.range half = Finset.range (p + 1) from congrArg Finset.range hp,
      Finset.sum_range_succ']
    have htail : ∑ r ∈ Finset.range p,
        s / (a + circDist ((((k₀ + (half + (r + 1))) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3 ≤
          2 / a ^ 2 := by
      have hrev : ∑ r ∈ Finset.range p,
            s / (a + circDist ((((k₀ + (half + (r + 1))) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3 =
          ∑ j ∈ Finset.range p,
            s / (a + circDist
              ((((k₀ + (half + (p - j))) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3 := by
        refine Finset.sum_bij (fun r _ ↦ p - 1 - r)
          (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
          (fun r₁ hr₁ r₂ hr₂ heq ↦ by
            have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega)
          (fun j hj ↦ ⟨p - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
            by have := Finset.mem_range.mp hj; omega⟩)
          (fun r hr ↦ by
            have := Finset.mem_range.mp hr
            rw [show p - (p - 1 - r) = r + 1 by omega])
      rw [hrev]
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (sum_telescoping_inv_cube hs_pos ha_ge p)
      have hjp : j < p := Finset.mem_range.mp hj
      have hr_lt : half + (p - j) < N := by omega
      have hsum_idx : ((half + (p - j) : ℕ) : ℝ) = (N : ℝ) - 1 - (j : ℝ) := by
        have hnat : half + (p - j) + (1 + j) = N := by omega
        have hcast : ((half + (p - j) : ℕ) : ℝ) + (1 + (j : ℝ)) = (N : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hδ_lo : 1 / 2 ≤ (((half + (p - j) : ℕ) : ℝ) + 1 / 2) * s - (tw - (k₀ : ℝ) * s) := by
        have hge : (half : ℝ) + 1 ≤ ((half + (p - j) : ℕ) : ℝ) := by
          have : half + 1 ≤ half + (p - j) := by omega
          exact_mod_cast this
        nlinarith
      have hδ_hi : (((half + (p - j) : ℕ) : ℝ) + 1 / 2) * s - (tw - (k₀ : ℝ) * s) ≤
          1 - ((j : ℝ) + 1 / 2) * s := by
        rw [hsum_idx]; nlinarith
      have hcd_val := (circDist_shift_eval hk₀_lt hr_lt hNs).2
        ⟨hδ_lo, by nlinarith [Nat.cast_nonneg (α := ℝ) j]⟩
      rw [hcd_val]
      exact div_le_div_of_nonneg_left hs_pos.le (pow_pos (by positivity) 3)
        (pow_le_pow_left₀ (by positivity) (by linarith) 3)
    calc ∑ r ∈ Finset.range p,
            s / (a + circDist ((((k₀ + (half + (r + 1))) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3 +
          s / (a + circDist ((((k₀ + (half + 0)) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3
        ≤ 2 / a ^ 2 + 1 / a ^ 2 := add_le_add htail (hsingle (half + 0))
      _ = 3 / a ^ 2 := by ring
  calc ∑ r ∈ Finset.range half,
          s / (a + circDist ((((k₀ + r) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3 +
        ∑ r ∈ Finset.range half,
          s / (a + circDist ((((k₀ + (half + r)) % N : ℕ) : ℝ) * s + (1 / 2) * s) tw) ^ 3
      ≤ 3 / a ^ 2 + 3 / a ^ 2 := add_le_add hfirst hsecond
    _ = 6 / a ^ 2 := by ring

private lemma level_sum_dyadic_le {w : ℂ} (hw_ge : 1 / 2 ≤ ‖w‖) (hw_lt : ‖w‖ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (2 ^ m),
        ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
          ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3) ≤
      162 * ((1 - ‖w‖) * (1 / 2 : ℝ) ^ m / ((1 - ‖w‖) + (1 / 2 : ℝ) ^ m) ^ 2) := by
  set s : ℝ := (1 / 2 : ℝ) ^ m
  set h : ℝ := 1 - ‖w‖
  set a : ℝ := h + s
  set tw : ℝ := unitAngle w
  have hs_pos : 0 < s := by positivity
  have hh_pos : 0 < h := sub_pos.mpr hw_lt
  have ha_pos : 0 < a := by positivity
  have htw_mem : tw ∈ Ico (0 : ℝ) 1 := unitAngle_mem_Ico w
  have h2ms : (2 : ℝ) ^ m * s = 1 := by
    dsimp only [s]; rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
  set N : ℕ := 2 ^ m
  set half : ℕ := 2 ^ (m - 1)
  have hN_eq : N = 2 * half := by
    dsimp only [N, half]
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hNs : (N : ℝ) * s = 1 := by dsimp only [N]; exact_mod_cast h2ms
  have hterm : ∀ k ∈ Finset.range N,
      h * s ^ 2 / ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3 ≤
        27 * (h * s) * (s / (a + circDist (((k : ℝ) + 1 / 2) * s) tw) ^ 3) := by
    intro k hk
    have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
    have hlb := norm_one_sub_conj_mul_dyadicCenter_ge_circDist hw_ge hw_lt hm hk_lt
    have hu_mem : ((k : ℝ) + 1 / 2) * s ∈ Ico (0 : ℝ) 1 := by
      constructor
      · positivity
      · have hk1 : (k : ℝ) + 1 / 2 < (2 : ℝ) ^ m := by
          have hk' : (k : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hk_lt
          linarith
        calc ((k : ℝ) + 1 / 2) * s < (2 : ℝ) ^ m * s := mul_lt_mul_of_pos_right hk1 hs_pos
          _ = 1 := h2ms
    have hcd_nn : 0 ≤ circDist (((k : ℝ) + 1 / 2) * s) tw := circDist_nonneg hu_mem htw_mem
    have hden_pos : 0 < (1 / 3 : ℝ) * (a + circDist (((k : ℝ) + 1 / 2) * s) tw) := by positivity
    have hcube : ((1 / 3 : ℝ) * (a + circDist (((k : ℝ) + 1 / 2) * s) tw)) ^ 3 ≤
        ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3 :=
      pow_le_pow_left₀ hden_pos.le hlb 3
    have hpow3 : ((1 / 3 : ℝ) * (a + circDist (((k : ℝ) + 1 / 2) * s) tw)) ^ 3 =
        (a + circDist (((k : ℝ) + 1 / 2) * s) tw) ^ 3 / 27 := by ring
    calc h * s ^ 2 / ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3
        ≤ h * s ^ 2 / ((1 / 3 : ℝ) * (a + circDist (((k : ℝ) + 1 / 2) * s) tw)) ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hden_pos 3) hcube
      _ = h * s ^ 2 / ((a + circDist (((k : ℝ) + 1 / 2) * s) tw) ^ 3 / 27) := by rw [hpow3]
      _ = 27 * (h * s) * (s / (a + circDist (((k : ℝ) + 1 / 2) * s) tw) ^ 3) := by
          rw [div_div_eq_mul_div]; ring
  have hsum_d : ∑ k ∈ Finset.range N,
      s / (a + circDist (((k : ℝ) + 1 / 2) * s) tw) ^ 3 ≤ 6 / a ^ 2 :=
    sum_circDist_inv_cube_le hs_pos (by dsimp only [a]; linarith) htw_mem hN_eq (by positivity) hNs
  calc ∑ k ∈ Finset.range N, h * s ^ 2 / ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3
      ≤ ∑ k ∈ Finset.range N,
          27 * (h * s) * (s / (a + circDist (((k : ℝ) + 1 / 2) * s) tw) ^ 3) :=
        Finset.sum_le_sum hterm
    _ = 27 * (h * s) * ∑ k ∈ Finset.range N,
          s / (a + circDist (((k : ℝ) + 1 / 2) * s) tw) ^ 3 := (Finset.mul_sum _ _ _).symm
    _ ≤ 27 * (h * s) * (6 / a ^ 2) := mul_le_mul_of_nonneg_left hsum_d (by positivity)
    _ = 162 * (h * s / a ^ 2) := by ring

private lemma geom_kernel_sum_le {h : ℝ} (hh : 0 < h) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, h * (1 / 2 : ℝ) ^ m / (h + (1 / 2 : ℝ) ^ m) ^ 2 ≤ 4 := by
  let S_le : Finset ℕ := (Finset.Icc 1 M).filter (fun m ↦ (1 / 2 : ℝ) ^ m ≤ h)
  let S_gt : Finset ℕ := (Finset.Icc 1 M).filter (fun m ↦ ¬ (1 / 2 : ℝ) ^ m ≤ h)
  have hpart : ∑ m ∈ Finset.Icc 1 M, h * (1 / 2 : ℝ) ^ m / (h + (1 / 2 : ℝ) ^ m) ^ 2 =
      (∑ m ∈ S_le, h * (1 / 2 : ℝ) ^ m / (h + (1 / 2 : ℝ) ^ m) ^ 2) +
      (∑ m ∈ S_gt, h * (1 / 2 : ℝ) ^ m / (h + (1 / 2 : ℝ) ^ m) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h1 : ∑ m ∈ S_le, h * (1 / 2 : ℝ) ^ m / (h + (1 / 2 : ℝ) ^ m) ^ 2 ≤ 2 := by
    rcases S_le.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty]; norm_num
    · let m₀ : ℕ := S_le.min' hne
      have hm₀_mem : m₀ ∈ S_le := S_le.min'_mem hne
      have hm₀_le : (1 / 2 : ℝ) ^ m₀ ≤ h := (Finset.mem_filter.mp hm₀_mem).2
      have hterm : ∀ m ∈ S_le,
          h * (1 / 2 : ℝ) ^ m / (h + (1 / 2 : ℝ) ^ m) ^ 2 ≤ (1 / 2 : ℝ) ^ m / h := by
        intro m _
        have hs : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
        rw [div_le_div_iff₀ (by positivity) hh]
        have hsq : h ^ 2 ≤ (h + (1 / 2 : ℝ) ^ m) ^ 2 := by nlinarith
        calc h * (1 / 2 : ℝ) ^ m * h = (1 / 2 : ℝ) ^ m * h ^ 2 := by ring
          _ ≤ (1 / 2 : ℝ) ^ m * (h + (1 / 2 : ℝ) ^ m) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hs.le
      have hsub : S_le ⊆ (Finset.range (M + 1)).image (fun d ↦ m₀ + d) := by
        intro m hm
        have hm_ge : m₀ ≤ m := S_le.min'_le m hm
        have hm_le_M : m ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        refine Finset.mem_image.mpr ⟨m - m₀, Finset.mem_range.mpr (by omega), by omega⟩
      calc ∑ m ∈ S_le, h * (1 / 2 : ℝ) ^ m / (h + (1 / 2 : ℝ) ^ m) ^ 2
          ≤ ∑ m ∈ S_le, (1 / 2 : ℝ) ^ m / h := Finset.sum_le_sum hterm
        _ ≤ ∑ m ∈ (Finset.range (M + 1)).image (fun d ↦ m₀ + d), (1 / 2 : ℝ) ^ m / h :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = (∑ d ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ d) * ((1 / 2 : ℝ) ^ m₀ / h) := by
            rw [Finset.sum_image (fun _ _ _ _ heq ↦ Nat.add_left_cancel heq), Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [pow_add]; ring
        _ ≤ 2 * 1 := by
            have hgeom : ∑ d ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ d ≤ 2 := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
                show ((1 / 2 : ℝ) ^ (M + 1) - 1) / (1 / 2 - 1) =
                  2 - 2 * (1 / 2 : ℝ) ^ (M + 1) by ring]
              have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
              linarith
            exact mul_le_mul hgeom ((div_le_one hh).mpr hm₀_le) (by positivity) (by norm_num)
        _ = 2 := mul_one 2
  have h2 : ∑ m ∈ S_gt, h * (1 / 2 : ℝ) ^ m / (h + (1 / 2 : ℝ) ^ m) ^ 2 ≤ 2 := by
    rcases S_gt.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty]; norm_num
    · let m₁ : ℕ := S_gt.max' hne
      have hm₁_mem : m₁ ∈ S_gt := S_gt.max'_mem hne
      have hm₁_gt : h < (1 / 2 : ℝ) ^ m₁ := lt_of_not_ge (Finset.mem_filter.mp hm₁_mem).2
      have hterm : ∀ m ∈ S_gt,
          h * (1 / 2 : ℝ) ^ m / (h + (1 / 2 : ℝ) ^ m) ^ 2 ≤ h * (2 : ℝ) ^ m := by
        intro m _
        have hs : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
        have hinv : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
          rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
        rw [div_le_iff₀ (by positivity)]
        have hsq : ((1 / 2 : ℝ) ^ m) ^ 2 ≤ (h + (1 / 2 : ℝ) ^ m) ^ 2 := by nlinarith
        calc h * (1 / 2 : ℝ) ^ m
            = h * (2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ 2 := by
              linear_combination -(h * (1 / 2 : ℝ) ^ m) * hinv
          _ ≤ h * (2 : ℝ) ^ m * (h + (1 / 2 : ℝ) ^ m) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
      have hsub : S_gt ⊆ Finset.range (m₁ + 1) := fun m hm ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (S_gt.le_max' m hm))
      calc ∑ m ∈ S_gt, h * (1 / 2 : ℝ) ^ m / (h + (1 / 2 : ℝ) ^ m) ^ 2
          ≤ ∑ m ∈ S_gt, h * (2 : ℝ) ^ m := Finset.sum_le_sum hterm
        _ ≤ ∑ m ∈ Finset.range (m₁ + 1), h * (2 : ℝ) ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = h * ∑ m ∈ Finset.range (m₁ + 1), (2 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
        _ ≤ h * (2 * (2 : ℝ) ^ m₁) := by
            refine mul_le_mul_of_nonneg_left ?_ hh.le
            rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), pow_succ]
            linarith
        _ ≤ (1 / 2 : ℝ) ^ m₁ * (2 * (2 : ℝ) ^ m₁) :=
            mul_le_mul_of_nonneg_right hm₁_gt.le (by positivity)
        _ = 2 := by
            have hinv : (1 / 2 : ℝ) ^ m₁ * (2 : ℝ) ^ m₁ = 1 := by
              rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
            linear_combination 2 * hinv
  linarith

/-- Uniform bound on the entire dyadic kernel error sum over levels `1 ≤ m ≤ M`. -/
lemma total_dyadic_sum_le {w : ℂ} (hw : ‖w‖ < 1) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m),
        ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
          ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3) ≤ 648 := by
  by_cases hw_half : ‖w‖ < 1 / 2
  · have h1 : ∀ m ∈ Finset.Icc 1 M,
        ∑ k ∈ Finset.range (2 ^ m),
          ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
            ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3) ≤ 8 * (1 / 2 : ℝ) ^ m := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hterm : ∀ k ∈ Finset.range (2 ^ m),
          (1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
            ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3 ≤ 8 * ((1 / 2 : ℝ) ^ m) ^ 2 := by
        intro k _
        have hden : (1 / 2 : ℝ) ≤ ‖1 - starRingEnd ℂ w * dkCenter m k‖ :=
          (by linarith : (1 / 2 : ℝ) ≤ 1 - ‖w‖).trans
            ((le_max_left _ _).trans (norm_one_sub_conj_mul_dyadicCenter_ge hw hm1))
        have hcube : (1 / 8 : ℝ) ≤ ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num) hden 3
          linarith
        have hnum : (1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 ≤ 1 * ((1 / 2 : ℝ) ^ m) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [norm_nonneg w]) (by positivity)
        calc (1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
                ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3
            ≤ (1 * ((1 / 2 : ℝ) ^ m) ^ 2) / (1 / 8 : ℝ) :=
              div_le_div₀ (by positivity) hnum (by norm_num) hcube
          _ = 8 * ((1 / 2 : ℝ) ^ m) ^ 2 := by ring
      calc ∑ k ∈ Finset.range (2 ^ m),
              ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
                ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3)
          ≤ ∑ _k ∈ Finset.range (2 ^ m), 8 * ((1 / 2 : ℝ) ^ m) ^ 2 := Finset.sum_le_sum hterm
        _ = (2 : ℝ) ^ m * (8 * ((1 / 2 : ℝ) ^ m) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
        _ = 8 * (1 / 2 : ℝ) ^ m := by
            have hinv : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
              rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
            linear_combination 8 * (1 / 2 : ℝ) ^ m * hinv
    calc ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m),
            ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
              ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3)
        ≤ ∑ m ∈ Finset.Icc 1 M, 8 * (1 / 2 : ℝ) ^ m := Finset.sum_le_sum h1
      _ ≤ ∑ m ∈ Finset.range (M + 1), 8 * (1 / 2 : ℝ) ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2))
            fun _ _ _ ↦ by positivity
      _ = 8 * ∑ m ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
            show ((1 / 2 : ℝ) ^ (M + 1) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (M + 1) by ring]
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
          linarith
      _ ≤ 648 := by norm_num
  · have hw_ge : 1 / 2 ≤ ‖w‖ := not_lt.mp hw_half
    calc ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m),
            ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
              ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3)
        ≤ ∑ m ∈ Finset.Icc 1 M,
            162 * ((1 - ‖w‖) * (1 / 2 : ℝ) ^ m / ((1 - ‖w‖) + (1 / 2 : ℝ) ^ m) ^ 2) :=
          Finset.sum_le_sum fun m hm ↦ level_sum_dyadic_le hw_ge hw (Finset.mem_Icc.mp hm).1
      _ = 162 * ∑ m ∈ Finset.Icc 1 M,
            (1 - ‖w‖) * (1 / 2 : ℝ) ^ m / ((1 - ‖w‖) + (1 / 2 : ℝ) ^ m) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 162 * 4 := mul_le_mul_of_nonneg_left (geom_kernel_sum_le (sub_pos.mpr hw) M) (by norm_num)
      _ = 648 := by norm_num

end DyadicSumBounds

section DyadicKernelApi

lemma dyadicLevel_def (h : ℝ) :
    dyadicLevel h = if hh : 0 < h then Nat.find (exists_pow_half_lt hh) else 1 := rfl

lemma unitAngle_def (z : ℂ) :
    unitAngle z = if Complex.arg z = Real.pi then 0
      else (Complex.arg z + Real.pi) / (2 * Real.pi) := rfl

lemma dyadicCenter_def (m k : ℕ) :
    dkCenter m k = -(((1 - (1 / 2 : ℝ) ^ m : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ m) : ℝ) : ℂ) *
        Complex.I)) := rfl

lemma dyadicKernel_def (w : ℂ) (m k : ℕ) :
    dyadicKernel w m k = (1 - ‖w‖ ^ 2) / ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 2 := rfl

@[simp]
lemma dyadicKernel_zero (m k : ℕ) : dyadicKernel 0 m k = 1 := by
  simp [dyadicKernel_def]

@[simp]
lemma unitAngle_neg_one : unitAngle (-1) = 0 := by
  simp [unitAngle_def, Complex.arg_neg_one]

lemma abs_dyadicKernel_one_le {w : ℂ} (hw : ‖w‖ < 1) (k : ℕ) :
    |dyadicKernel w 1 k| ≤ 4 := by
  rw [dyadicKernel_def]
  have hden : (1 / 2 : ℝ) ≤ ‖1 - starRingEnd ℂ w * dkCenter 1 k‖ := by
    simpa using (le_max_right _ _).trans
      (norm_one_sub_conj_mul_dyadicCenter_ge hw le_rfl (k := k))
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw
  rw [abs_of_nonneg (div_nonneg h1w_pos.le (sq_nonneg _))]
  have hsq : (1 / 4 : ℝ) ≤ ‖1 - starRingEnd ℂ w * dkCenter 1 k‖ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hden 2; linarith
  calc (1 - ‖w‖ ^ 2) / ‖1 - starRingEnd ℂ w * dkCenter 1 k‖ ^ 2
      ≤ 1 / (1 / 4 : ℝ) :=
        div_le_div₀ zero_le_one (by nlinarith [norm_nonneg w]) (by norm_num) hsq
    _ = 4 := by norm_num

end DyadicKernelApi

end Complex
