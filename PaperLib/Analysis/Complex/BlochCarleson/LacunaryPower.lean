module

public import PaperLib.Analysis.Complex.DiskSpace.Bloch

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex

/-!
# Explicit Lacunary Power Series in the Bloch Space

This module constructs `Complex.lacunaryPowerBloch` for the base-$b$ lacunary power series
$\sum_{m=0}^\infty z^{b^{m+1}}$ ($b \ge 2$) in `Complex.DiskBlochSpace`, establishing termwise
complex differentiability on the open unit disc and the sharp block-sum Bloch seminorm bound
$(1 - |z|^2)|f'(z)| \le \frac{2b}{b - 1}$.

## Main declarations

* `Complex.lacunaryPowerSeries`, `Complex.summable_lacunaryPowerSeries_term`,
  `Complex.hasDerivAt_lacunaryPowerSeries`, `Complex.differentiableOn_lacunaryPowerSeries`,
  `Complex.one_sub_sq_mul_norm_deriv_lacunaryPowerSeries_le`,
  `Complex.satisfiesBlochBound_lacunaryPowerSeries`.
* `Complex.lacunaryPowerBloch`, `Complex.one_sub_sq_mul_norm_deriv_lacunaryPowerBloch_le`,
  `Complex.norm_lacunaryPowerBloch_le`, `Complex.lacunaryPowerBloch_ne_zero`.
-/

@[expose] public section

namespace Complex

open Filter Finset Metric Set Topology

/-! ### 3. Explicit Lacunary Power Series in `DiskBlochSpace` -/

section LacunaryBloch

/-- The base-$b$ lacunary power series $\sum_{m=0}^\infty z^{b^{m+1}}$. -/
noncomputable def lacunaryPowerSeries (b : ℕ) (z : ℂ) : ℂ := ∑' m : ℕ, z ^ (b ^ (m + 1))

lemma lacunaryPowerSeries_def (b : ℕ) (z : ℂ) :
    lacunaryPowerSeries b z = ∑' m : ℕ, z ^ (b ^ (m + 1)) := rfl

@[simp, grind =] lemma lacunaryPowerSeries_zero (b : ℕ) (hb : 1 ≤ b) :
    lacunaryPowerSeries b 0 = 0 := by
  rw [lacunaryPowerSeries_def]
  have h0 : ∀ m : ℕ, (0 : ℂ) ^ (b ^ (m + 1)) = 0 := fun m ↦
    zero_pow (Nat.ne_of_gt (pow_pos (by omega : 0 < b) (m + 1)))
  simp [h0]

private lemma m_add_one_le_pow {b : ℕ} (hb : 2 ≤ b) (m : ℕ) : m + 1 ≤ b ^ (m + 1) := by
  induction m with
  | zero => simp; omega
  | succ m ih =>
    rw [pow_succ]; calc m + 2 ≤ 2 * (m + 1) := by omega
      _ ≤ b * b ^ (m + 1) := Nat.mul_le_mul hb ih
      _ = b ^ (m + 1) * b := mul_comm _ _

private lemma summable_lacunary_deriv_norm {b : ℕ} (hb : 2 ≤ b) {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R < 1) :
    Summable fun m : ℕ ↦ ((b ^ (m + 1) : ℕ) : ℝ) * R ^ (b ^ (m + 1) - 1) := by
  have hinj : Function.Injective (fun m : ℕ ↦ b ^ (m + 1)) := fun _ _ heq ↦ by
    have := Nat.pow_right_injective hb heq; omega
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) * R ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_of_nonneg hR0]; exact hR1)
  have hlin_sum : Summable fun n : ℕ ↦ (n : ℝ) * R ^ (n - 1) := by
    rw [← summable_nat_add_iff 1]
    exact (h1.add (summable_geometric_of_lt_one hR0 hR1)).congr fun _ ↦ by push_cast; simp [add_mul]
  exact hlin_sum.comp_injective hinj

/-- Summability of `fun m ↦ z ^ (b ^ (m + 1))` on `Metric.ball (0 : ℂ) 1` for $b \ge 2$. -/
theorem summable_lacunaryPowerSeries_term {b : ℕ} (hb : 2 ≤ b) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Summable fun m : ℕ ↦ z ^ (b ^ (m + 1)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg z) hz1)
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg z) hz1.le ((Nat.le_succ m).trans (m_add_one_le_pow hb m))

/-- Termwise complex derivative of `lacunaryPowerSeries b` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasDerivAt_lacunaryPowerSeries {b : ℕ} (hb : 2 ≤ b) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (lacunaryPowerSeries b)
      (∑' m : ℕ, ((b ^ (m + 1) : ℕ) : ℂ) * z ^ (b ^ (m + 1) - 1)) z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let R : ℝ := (‖z‖ + 1) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg z]
  have hzR : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; dsimp [R]; linarith
  change HasDerivAt (fun w : ℂ ↦ ∑' m : ℕ, w ^ (b ^ (m + 1))) _ z
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun m (w : ℂ) ↦ w ^ (b ^ (m + 1)))
    (g' := fun m (w : ℂ) ↦ ((b ^ (m + 1) : ℕ) : ℂ) * w ^ (b ^ (m + 1) - 1))
    (summable_lacunary_deriv_norm hb hR_pos.le (by dsimp [R]; linarith))
    isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun m w _ ↦ hasDerivAt_pow (b ^ (m + 1)) w)
    (fun m w hw ↦ by
      rw [norm_mul, Complex.norm_natCast, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le _) (Nat.cast_nonneg _))
    hzR (summable_lacunaryPowerSeries_term hb hz) hzR

private lemma lacunary_bloch_real_bound {b : ℕ} (hb : 2 ≤ b) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - r ^ 2) * (∑' m : ℕ, ((b ^ (m + 1) : ℕ) : ℝ) * r ^ (b ^ (m + 1) - 1)) ≤
      (2 * (b : ℝ)) / ((b : ℝ) - 1) := by
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_sub : 0 < (b : ℝ) - 1 := by linarith
  have hterm : ∀ m : ℕ, ((b ^ (m + 1) : ℕ) : ℝ) * r ^ (b ^ (m + 1) - 1) ≤
      ((b : ℝ) / ((b : ℝ) - 1)) * ∑ j ∈ Finset.Ico (b ^ m) (b ^ (m + 1)), r ^ (j - 1) := fun m ↦ by
    have hcard : (Finset.Ico (b ^ m) (b ^ (m + 1))).card = b ^ m * (b - 1) := by
      rw [Nat.card_Ico, pow_succ]; exact (Nat.mul_sub_one (b ^ m) b).symm
    have hsum_ge : ((b ^ m * (b - 1) : ℕ) : ℝ) * r ^ (b ^ (m + 1) - 1) ≤
        ∑ j ∈ Finset.Ico (b ^ m) (b ^ (m + 1)), r ^ (j - 1) := by
      rw [← nsmul_eq_mul, ← hcard, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj ↦
        pow_le_pow_of_le_one hr0 hr1.le (by have := (Finset.mem_Ico.mp hj).2; omega)
    have hcoef : ((b ^ (m + 1) : ℕ) : ℝ) =
        ((b : ℝ) / ((b : ℝ) - 1)) * ((b ^ m * (b - 1) : ℕ) : ℝ) := by
      rw [pow_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
      field_simp [hb_sub.ne']
    rw [hcoef, mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hpart : ∀ M : ℕ,
      (1 - r ^ 2) * ∑ m ∈ Finset.range M, ((b ^ (m + 1) : ℕ) : ℝ) * r ^ (b ^ (m + 1) - 1) ≤
        (2 * (b : ℝ)) / ((b : ℝ) - 1) := fun M ↦ by
    have htele : ∑ m ∈ Finset.range M, ∑ j ∈ Finset.Ico (b ^ m) (b ^ (m + 1)), r ^ (j - 1) =
        ∑ j ∈ Finset.Ico 1 (b ^ M), r ^ (j - 1) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_Ico_consecutive _
          (Nat.one_le_pow M b (by omega)) (Nat.pow_le_pow_right (by omega) (Nat.le_succ M))]
    have hgeom : (1 - r) * ∑ j ∈ Finset.Ico 1 (b ^ M), r ^ (j - 1) ≤ 1 := by
      have hsub : ∑ j ∈ Finset.Ico 1 (b ^ M), r ^ (j - 1) =
          ∑ k ∈ Finset.range (b ^ M - 1), r ^ k := by
        refine Finset.sum_bij (fun j _ ↦ j - 1)
          (fun _ hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
          (fun _ hj₁ _ hj₂ h ↦ by
            have := (Finset.mem_Ico.mp hj₁).1; have := (Finset.mem_Ico.mp hj₂).1; omega)
          (fun k hk ↦ by
            have := Finset.mem_range.mp hk; have := Nat.one_le_pow M b (by omega)
            exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ ↦ rfl)
      rw [hsub, mul_comm, geom_sum_mul_neg, sub_le_self_iff]; positivity
    have hsum_m : ∑ m ∈ Finset.range M, ((b ^ (m + 1) : ℕ) : ℝ) * r ^ (b ^ (m + 1) - 1) ≤
        ((b : ℝ) / ((b : ℝ) - 1)) * ∑ j ∈ Finset.Ico 1 (b ^ M), r ^ (j - 1) :=
      (Finset.sum_le_sum fun m _ ↦ hterm m).trans_eq (by rw [← Finset.mul_sum, htele])
    calc (1 - r ^ 2) * ∑ m ∈ Finset.range M, ((b ^ (m + 1) : ℕ) : ℝ) * r ^ (b ^ (m + 1) - 1)
        ≤ ((b : ℝ) / ((b : ℝ) - 1)) * (1 + r) *
            ((1 - r) * ∑ j ∈ Finset.Ico 1 (b ^ M), r ^ (j - 1)) := by
          linarith [mul_le_mul_of_nonneg_left hsum_m (by nlinarith : 0 ≤ 1 - r ^ 2)]
      _ ≤ ((b : ℝ) / ((b : ℝ) - 1)) * 2 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hgeom
            (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity)
      _ = (2 * (b : ℝ)) / ((b : ℝ) - 1) := by ring
  refine (le_div_iff₀' (by nlinarith)).mp ?_
  exact (summable_lacunary_deriv_norm hb hr0 hr1).tsum_le_of_sum_range_le fun M ↦
    (le_div_iff₀' (by nlinarith)).mpr (hpart M)

/-- Holomorphicity of `lacunaryPowerSeries b` on `Metric.ball (0 : ℂ) 1` for $b \ge 2$. -/
theorem differentiableOn_lacunaryPowerSeries {b : ℕ} (hb : 2 ≤ b) :
    DifferentiableOn ℂ (lacunaryPowerSeries b) (ball (0 : ℂ) 1) := fun _ hz ↦
  (hasDerivAt_lacunaryPowerSeries hb hz).differentiableAt.differentiableWithinAt

/-- Pointwise weighted derivative bound `(1 - ‖z‖ ^ 2) * ‖deriv (lacunaryPowerSeries b) z‖ ≤
2 * b / (b - 1)` on `Metric.ball (0 : ℂ) 1` for $b \ge 2$. -/
theorem one_sub_sq_mul_norm_deriv_lacunaryPowerSeries_le {b : ℕ} (hb : 2 ≤ b) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (lacunaryPowerSeries b) z‖ ≤ (2 * (b : ℝ)) / ((b : ℝ) - 1) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [(hasDerivAt_lacunaryPowerSeries hb hz).deriv]
  have hs := summable_lacunary_deriv_norm hb (norm_nonneg z) hz1
  have hnorm_tsum : ‖∑' m : ℕ, ((b ^ (m + 1) : ℕ) : ℂ) * z ^ (b ^ (m + 1) - 1)‖ ≤
      ∑' m : ℕ, ((b ^ (m + 1) : ℕ) : ℝ) * ‖z‖ ^ (b ^ (m + 1) - 1) :=
    (norm_tsum_le_tsum_norm (hs.congr fun _ ↦ by rw [norm_mul, Complex.norm_natCast, norm_pow]))
      |>.trans_eq (by congr 1; ext m; rw [norm_mul, Complex.norm_natCast, norm_pow])
  exact (mul_le_mul_of_nonneg_left hnorm_tsum (by nlinarith [norm_nonneg z])).trans
    (lacunary_bloch_real_bound hb (norm_nonneg z) hz1)

/-- `lacunaryPowerSeries b` satisfies `SatisfiesBlochBound` on the unit disc for every $b \ge 2$. -/
theorem satisfiesBlochBound_lacunaryPowerSeries {b : ℕ} (hb : 2 ≤ b) :
    SatisfiesBlochBound (lacunaryPowerSeries b) :=
  ⟨(2 * (b : ℝ)) / ((b : ℝ) - 1), fun _ hz ↦
    one_sub_sq_mul_norm_deriv_lacunaryPowerSeries_le hb hz⟩

/-- Bundled base-$b$ lacunary power series $\sum_{m=0}^\infty z^{b^{m+1}}$ in
`Complex.DiskBlochSpace` ($b \ge 2$). -/
noncomputable def lacunaryPowerBloch (b : ℕ) (hb : 2 ≤ b) : DiskBlochSpace :=
  DiskBlochSpace.mkOfDifferentiableOn (lacunaryPowerSeries b)
    (differentiableOn_lacunaryPowerSeries hb) (satisfiesBlochBound_lacunaryPowerSeries hb)

lemma lacunaryPowerBloch_def (b : ℕ) (hb : 2 ≤ b) :
    lacunaryPowerBloch b hb =
      DiskBlochSpace.mkOfDifferentiableOn (lacunaryPowerSeries b)
        (differentiableOn_lacunaryPowerSeries hb)
        (satisfiesBlochBound_lacunaryPowerSeries hb) := rfl

@[simp, grind =] lemma lacunaryPowerBloch_apply_of_mem (b : ℕ) (hb : 2 ≤ b) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : lacunaryPowerBloch b hb z = lacunaryPowerSeries b z :=
  DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz

/-- Vanishing at the origin `lacunaryPowerBloch b hb 0 = 0` ($b \ge 2$). -/
@[grind =] lemma lacunaryPowerBloch_zero_apply (b : ℕ) (hb : 2 ≤ b) :
    lacunaryPowerBloch b hb 0 = 0 := by
  rw [lacunaryPowerBloch_apply_of_mem b hb (mem_ball_self one_pos),
    lacunaryPowerSeries_zero b (by omega)]

/-- Uniform Bloch derivative bound `(1 - ‖z‖ ^ 2) * ‖deriv (lacunaryPowerBloch b hb) z‖ ≤
2 * b / (b - 1)` on `Metric.ball (0 : ℂ) 1`. -/
theorem one_sub_sq_mul_norm_deriv_lacunaryPowerBloch_le (b : ℕ) (hb : 2 ≤ b) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (lacunaryPowerBloch b hb) z‖ ≤ (2 * (b : ℝ)) / ((b : ℝ) - 1) := by
  rw [lacunaryPowerBloch_def, DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
  exact one_sub_sq_mul_norm_deriv_lacunaryPowerSeries_le hb hz

/-- Bloch norm bound `‖lacunaryPowerBloch b hb‖ ≤ 2 * b / (b - 1)`. -/
theorem norm_lacunaryPowerBloch_le (b : ℕ) (hb : 2 ≤ b) :
    ‖lacunaryPowerBloch b hb‖ ≤ (2 * (b : ℝ)) / ((b : ℝ) - 1) := by
  rw [DiskBlochSpace.norm_le_iff, lacunaryPowerBloch_zero_apply, norm_zero, sub_zero]
  exact fun _ hz ↦ one_sub_sq_mul_norm_deriv_lacunaryPowerBloch_le b hb hz

/-- Nontriviality witness: `lacunaryPowerBloch b hb ≠ 0` in `DiskBlochSpace` for every $b \ge 2$. -/
theorem lacunaryPowerBloch_ne_zero (b : ℕ) (hb : 2 ≤ b) : lacunaryPowerBloch b hb ≠ 0 := by
  intro hzero
  have hmem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hval : lacunaryPowerBloch b hb (1 / 2 : ℂ) = 0 := by
    simpa using DFunLike.congr_fun hzero (1 / 2 : ℂ)
  rw [lacunaryPowerBloch_apply_of_mem b hb hmem, lacunaryPowerSeries_def] at hval
  have hre := congrArg Complex.re hval; simp only [zero_re] at hre
  have hsum_real : Summable fun m : ℕ ↦ ((1 / 2 : ℝ) ^ (b ^ (m + 1))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun _ ↦ by rw [norm_pow]; norm_num) (summable_lacunaryPowerSeries_term hb hmem).norm
  have hcast : (fun m : ℕ ↦ ((1 / 2 : ℂ) ^ (b ^ (m + 1)))) =
      fun m : ℕ ↦ (((1 / 2 : ℝ) ^ (b ^ (m + 1)) : ℝ) : ℂ) := by ext; push_cast; rfl
  rw [hcast, ← Complex.ofReal_tsum, Complex.ofReal_re] at hre
  linarith [lt_of_lt_of_le (by positivity : 0 < (1 / 2 : ℝ) ^ (b ^ 1))
    (hsum_real.le_tsum 0 fun _ _ ↦ by positivity)]

end LacunaryBloch

end Complex
