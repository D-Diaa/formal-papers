module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Dist
public import PaperLib.Analysis.InnerProductSpace.SpectralScale
public import PaperLib.Analysis.Interpolation.HilbertMultiscale.Spectral

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries

/-!
# Discrete Schur Inequalities, Spectral Inner Products, and Multiscale Norm Equivalences

Discrete geometric-decay Young/Schur convolution inequalities on `ℓ²(ℕ)`, spectral inner products
and Riesz duality on Hilbert spectral scales, strengthened Cauchy–Schwarz inequalities, and
Dahmen–Stevenson / Oswald multiscale and tail-projection norm equivalences on nested Hilbert
subspaces satisfying Jackson and Bernstein inequalities.

## Main declarations

- `schur_l2_geometric_decay_finset`, `schur_l2_geometric_decay`, `sum_bilin_geometric_decay_le`
- `HilbertBasis.spectralInner`, `HilbertBasis.abs_spectralInner_le`,
  `HilbertBasis.spectralNormSq_sum`, `HilbertBasis.abs_inner_le_spectralNorm_neg_mul`,
  `HilbertBasis.spectralNorm_neg_eq_sSup_inner_div`
- `multiscaleDetail`, `sum_multiscaleDetail`, `inner_multiscaleDetail_eq_zero`, `bernstein_interp`
- `norm_sq_proj_eq_sum_detail`, `norm_sq_eq_tsum_detail`, `strengthenedCauchySchwarz_detail`,
  `strengthenedCauchySchwarz_sum`
- `tsum_tail_proj_le_spectralNormSq`, `multiscaleNormEquiv_finset`, `multiscaleNormEquiv_pos`,
  `tailProjNormEquiv_pos`, `witness_multiscale_l2`
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace lp

private lemma rpow_sq_eq {x a : ℝ} (hx : 0 ≤ x) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; push_cast; ring

private lemma rpow_nat_pow_eq {x a : ℝ} (hx : 0 ≤ x) (n : ℕ) : (x ^ a) ^ n = x ^ ((n : ℝ) * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; ring

/-! ### 1. Discrete Geometric-Decay Schur Inequality -/

section DiscreteSchur

private lemma tsum_geom_dist_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable (fun j : ℕ ↦ r ^ Nat.dist k j) ∧ ∑' j : ℕ, r ^ Nat.dist k j ≤ (1 + r) / (1 - r) := by
  have hg := summable_geometric_of_lt_one hr0 hr1
  have hdist (n : ℕ) : Nat.dist k (n + k) = n := by
    rw [Nat.dist_eq_sub_of_le (Nat.le_add_left k n), Nat.add_sub_cancel]
  have hs : Summable fun j : ℕ ↦ r ^ Nat.dist k j :=
    (summable_nat_add_iff k).1 (hg.congr fun n ↦ by rw [hdist])
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add k, show ∑' n : ℕ, r ^ Nat.dist k (n + k) = (1 - r)⁻¹ by
    simpa only [hdist] using tsum_geometric_of_lt_one hr0 hr1,
    show (1 + r) / (1 - r) = r * (1 - r)⁻¹ + (1 - r)⁻¹ by rw [div_eq_mul_inv]; ring]
  have heq : ∑ j ∈ Finset.range k, r ^ Nat.dist k j = ∑ n ∈ Finset.range k, r * r ^ n := by
    rw [← Finset.sum_range_reflect (fun n ↦ r * r ^ n) k]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.1 hj
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega), show k - j = (k - 1 - j) + 1 by omega,
      pow_succ']
  linarith [show ∑ j ∈ Finset.range k, r ^ Nat.dist k j ≤ r * (1 - r)⁻¹ by
    rw [heq, ← Finset.mul_sum, ← tsum_geometric_of_lt_one hr0 hr1]
    exact mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ fun _ _ ↦ pow_nonneg hr0 _) hr0]

private lemma finset_geom_cs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (s : Finset ℕ) (a : ℕ → ℝ)
    (k : ℕ) : (∑ j ∈ s, r ^ Nat.dist k j * |a j|) ^ 2 ≤
      ((1 + r) / (1 - r)) * ∑ j ∈ s, r ^ Nat.dist k j * (a j) ^ 2 := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun j ↦ Real.sqrt (r ^ Nat.dist k j))
    (fun j ↦ Real.sqrt (r ^ Nat.dist k j) * |a j|)
  simp_rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hr0 _), mul_pow,
    Real.sq_sqrt (pow_nonneg hr0 _), sq_abs] at h1
  obtain ⟨hs, hle⟩ := tsum_geom_dist_le hr0 hr1 k
  exact h1.trans <| mul_le_mul_of_nonneg_right ((hs.sum_le_tsum s fun _ _ ↦ by positivity).trans
    hle) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hr0 _) (sq_nonneg _))

/-- Discrete Young/Schur geometric-decay convolution inequality on finite index sets. -/
theorem schur_l2_geometric_decay_finset {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (s : Finset ℕ)
    (a : ℕ → ℝ) : ∑ k ∈ s, (∑ j ∈ s, r ^ Nat.dist k j * |a j|) ^ 2 ≤
      ((1 + r) / (1 - r)) ^ 2 * ∑ k ∈ s, (a k) ^ 2 := by
  set M := (1 + r) / (1 - r)
  have hM : 0 ≤ M := div_nonneg (by linarith) (by linarith)
  calc ∑ k ∈ s, (∑ j ∈ s, r ^ Nat.dist k j * |a j|) ^ 2
      ≤ M * ∑ j ∈ s, (∑ k ∈ s, r ^ Nat.dist k j) * (a j) ^ 2 :=
        (Finset.sum_le_sum fun k _ ↦ finset_geom_cs hr0 hr1 s a k).trans_eq <| by
          rw [← Finset.mul_sum, Finset.sum_comm]
          exact congrArg (M * ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul])
    _ ≤ M * ∑ j ∈ s, M * (a j) ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
        obtain ⟨hs, hle⟩ := tsum_geom_dist_le hr0 hr1 j
        exact mul_le_mul_of_nonneg_right (by simpa only [Nat.dist_comm] using
          (hs.sum_le_tsum s fun _ _ ↦ pow_nonneg hr0 _).trans hle) (sq_nonneg _)) hM
    _ = M ^ 2 * ∑ j ∈ s, (a j) ^ 2 := by rw [← Finset.mul_sum]; ring

/-- Discrete Young/Schur geometric-decay convolution inequality on `ℓ²(ℕ)`. -/
theorem schur_l2_geometric_decay {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {a : ℕ → ℝ}
    (ha : Summable fun k : ℕ ↦ (a k) ^ 2) :
    (∀ k, Summable fun j : ℕ ↦ r ^ Nat.dist k j * |a j|) ∧
      Summable (fun k : ℕ ↦ (∑' j : ℕ, r ^ Nat.dist k j * |a j|) ^ 2) ∧
      ∑' k : ℕ, (∑' j : ℕ, r ^ Nat.dist k j * |a j|) ^ 2 ≤
        ((1 + r) / (1 - r)) ^ 2 * ∑' k : ℕ, (a k) ^ 2 := by
  set M := (1 + r) / (1 - r)
  have hM : 0 ≤ M := div_nonneg (by linarith) (by linarith)
  have hrow (k : ℕ) : Summable fun j : ℕ ↦ r ^ Nat.dist k j * |a j| :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ by
      have := (sq (r ^ Nat.dist k j)).trans_le <|
        mul_le_of_le_one_right (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1.le)
      nlinarith [sq_nonneg (r ^ Nat.dist k j - |a j|), sq_abs (a j)])
      (((tsum_geom_dist_le hr0 hr1 k).1.mul_left (1 / 2)).add (ha.mul_left (1 / 2)))
  have hdom (k : ℕ) : Summable fun j : ℕ ↦ r ^ Nat.dist k j * (a j) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun _ ↦ mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr0 hr1.le)) ha
  have hcs (k : ℕ) : (∑' j : ℕ, r ^ Nat.dist k j * |a j|) ^ 2 ≤
      M * ∑' j : ℕ, r ^ Nat.dist k j * (a j) ^ 2 := by
    have hnn : 0 ≤ M * ∑' j : ℕ, r ^ Nat.dist k j * (a j) ^ 2 :=
      mul_nonneg hM (tsum_nonneg fun _ ↦ by positivity)
    refine (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ by positivity) ((hrow k).tsum_le_of_sum_le fun s ↦
      le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) <|
        (finset_geom_cs hr0 hr1 s a k).trans <| (mul_le_mul_of_nonneg_left
          ((hdom k).sum_le_tsum s fun _ _ ↦ by positivity) hM).trans_eq
          (Real.sq_sqrt hnn).symm) 2).trans_eq (Real.sq_sqrt hnn)
  have hfin (s : Finset ℕ) :
      ∑ k ∈ s, (∑' j : ℕ, r ^ Nat.dist k j * |a j|) ^ 2 ≤ M ^ 2 * ∑' j : ℕ, (a j) ^ 2 := by
    have hcol (j : ℕ) : (∑ k ∈ s, r ^ Nat.dist k j) * (a j) ^ 2 ≤ M * (a j) ^ 2 := by
      obtain ⟨hg, hle⟩ := tsum_geom_dist_le hr0 hr1 j
      exact mul_le_mul_of_nonneg_right (by simpa only [Nat.dist_comm] using
        (hg.sum_le_tsum s fun _ _ ↦ pow_nonneg hr0 _).trans hle) (sq_nonneg _)
    have h1 : ∑ k ∈ s, (∑' j : ℕ, r ^ Nat.dist k j * |a j|) ^ 2 ≤
        M * ∑' j : ℕ, (∑ k ∈ s, r ^ Nat.dist k j) * (a j) ^ 2 :=
      (Finset.sum_le_sum fun k _ ↦ hcs k).trans_eq <| by
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun k _ ↦ hdom k)]
        exact congrArg (M * ·) (tsum_congr fun _ ↦ (Finset.sum_mul _ _ _).symm)
    refine (h1.trans <| mul_le_mul_of_nonneg_left (((summable_sum fun k _ ↦ hdom k).congr fun _ ↦
      (Finset.sum_mul _ _ _).symm).tsum_le_tsum hcol (ha.mul_left M)) hM).trans_eq ?_
    rw [tsum_mul_left]; ring
  have hout := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hrow, hout, hout.tsum_le_of_sum_le hfin⟩

/-- Quadratic form bound for geometric-decay matrices. -/
theorem sum_bilin_geometric_decay_le {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (s : Finset ℕ) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {B : ℕ → ℕ → ℝ}
    (hB : ∀ k ∈ s, ∀ j ∈ s, B k j ≤ C * r ^ Nat.dist k j * a k * a j) :
    ∑ k ∈ s, ∑ j ∈ s, B k j ≤ C * ((1 + r) / (1 - r)) * ∑ k ∈ s, (a k) ^ 2 := by
  have h1 : ∑ k ∈ s, ∑ j ∈ s, B k j ≤ C * ∑ k ∈ s, a k * (∑ j ∈ s, r ^ Nat.dist k j * |a j|) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [abs_of_nonneg (ha j)]; exact (hB k hk j hj).trans_eq (by ring)
  have hsqrt := (Real.sqrt_le_sqrt (schur_l2_geometric_decay_finset hr0 hr1 s a)).trans_eq <| by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
  have h2 := (Real.sum_mul_le_sqrt_mul_sqrt s a _).trans <|
    (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)).trans_eq <| by
      rw [← mul_left_comm, ← sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 hC)).trans_eq (by ring)

end DiscreteSchur

/-! ### 2. Spectral Inner Products and Riesz Duality on Hilbert Spectral Scales -/

namespace HilbertBasis

section SpectralInnerAndDuality

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)

private lemma summable_repr_sq (u : H) : Summable fun i ↦ (b.repr u i) ^ 2 := by
  simpa only [b.inSpectralSpace_iff, Real.rpow_zero, one_mul] using
    b.inSpectralSpace_zero_exp (fun _ ↦ 1) u

/-- Spectral inner product `⟪x, y⟫_{H^s} = ∑' i, (ev i)^s * b.repr x i * b.repr y i`. -/
def spectralInner (ev : ι → ℝ) (s : ℝ) (x y : H) : ℝ := ∑' i, (ev i) ^ s * b.repr x i * b.repr y i

theorem spectralInner_def (ev : ι → ℝ) (s : ℝ) (x y : H) :
    b.spectralInner ev s x y = ∑' i, (ev i) ^ s * b.repr x i * b.repr y i := (rfl)

@[simp, grind =] theorem spectralInner_self (ev : ι → ℝ) (s : ℝ) (x : H) :
    b.spectralInner ev s x x = b.spectralNormSq ev s x := by
  rw [spectralInner_def, b.spectralNormSq_def]; exact tsum_congr fun _ ↦ by ring

theorem spectralInner_comm (ev : ι → ℝ) (s : ℝ) (x y : H) :
    b.spectralInner ev s x y = b.spectralInner ev s y x := by
  rw [spectralInner_def, spectralInner_def]; exact tsum_congr fun _ ↦ by ring

theorem spectralInner_zero_exp (ev : ι → ℝ) (x y : H) : b.spectralInner ev 0 x y = ⟪x, y⟫_ℝ := by
  rw [spectralInner_def, ← (b.hasSum_inner_mul_inner x y).tsum_eq]
  exact tsum_congr fun i ↦ by
    rw [Real.rpow_zero, one_mul, real_inner_comm (b i), ← b.repr_apply_apply, ← b.repr_apply_apply]

theorem spectralNormSq_eq_spectralScaleEnergy (ev : ι → ℝ) (s : ℝ) (x : H) :
    b.spectralNormSq ev s x = lp.spectralScaleEnergy ev s (b.repr x) := by
  rw [b.spectralNormSq_def, lp.spectralScaleEnergy_def]

/-- Shifted Cauchy–Schwarz inequality on Hilbert spectral scales. -/
theorem abs_spectralInner_le {ev : ι → ℝ} (hev : ∀ i, 0 < ev i) (s₁ s₂ : ℝ) {x y : H}
    (hx : b.InSpectralSpace ev s₁ x) (hy : b.InSpectralSpace ev s₂ y) :
    Summable (fun i ↦ (ev i) ^ ((s₁ + s₂) / 2) * b.repr x i * b.repr y i) ∧
      |b.spectralInner ev ((s₁ + s₂) / 2) x y| ≤
        b.spectralNorm ev s₁ x * b.spectralNorm ev s₂ y := by
  have hfac (i : ι) : (ev i) ^ ((s₁ + s₂) / 2) * b.repr x i * b.repr y i =
      ((ev i) ^ (s₁ / 2) * b.repr x i) * ((ev i) ^ (s₂ / 2) * b.repr y i) := by
    rw [show (ev i) ^ ((s₁ + s₂) / 2) = (ev i) ^ (s₁ / 2) * (ev i) ^ (s₂ / 2) by
      rw [← Real.rpow_add (hev i)]; congr 1; ring]; ring
  have hsq (s : ℝ) (z : H) (i : ι) :
      ((ev i) ^ (s / 2) * b.repr z i) ^ 2 = (ev i) ^ s * (b.repr z i) ^ 2 := by
    rw [mul_pow, rpow_sq_eq (hev i).le]; congr 2; ring
  have habs : Summable fun i ↦ |(ev i) ^ ((s₁ + s₂) / 2) * b.repr x i * b.repr y i| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ by
      rw [hfac i, abs_mul]
      nlinarith [sq_nonneg (|(ev i) ^ (s₁ / 2) * b.repr x i| - |(ev i) ^ (s₂ / 2) * b.repr y i|),
        sq_abs ((ev i) ^ (s₁ / 2) * b.repr x i), sq_abs ((ev i) ^ (s₂ / 2) * b.repr y i),
        hsq s₁ x i, hsq s₂ y i])
      ((((b.inSpectralSpace_iff ev s₁ x).1 hx).mul_left (1 / 2)).add
        (((b.inSpectralSpace_iff ev s₂ y).1 hy).mul_left (1 / 2)))
  have hfin (s : Finset ι) : ∑ i ∈ s, |(ev i) ^ ((s₁ + s₂) / 2) * b.repr x i * b.repr y i| ≤
      b.spectralNorm ev s₁ x * b.spectralNorm ev s₂ y := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hfac i, abs_mul]]
    refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun i ↦ |(ev i) ^ (s₁ / 2) * b.repr x i|)
      (fun i ↦ |(ev i) ^ (s₂ / 2) * b.repr y i|)).trans ?_
    rw [b.spectralNorm_def, b.spectralNorm_def, b.spectralNormSq_def, b.spectralNormSq_def]
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) <;>
    · simp_rw [sq_abs, hsq]; exact ((b.inSpectralSpace_iff ev _ _).1 ‹_›).sum_le_tsum s fun i _ ↦
        mul_nonneg (Real.rpow_nonneg (hev i).le _) (sq_nonneg _)
  refine ⟨habs.of_abs, ?_⟩; rw [spectralInner_def, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using habs)).trans
    (by simpa only [Real.norm_eq_abs] using habs.tsum_le_of_sum_le hfin)

/-- Bilinear expansion of `b.spectralNormSq ev s (∑ k ∈ t, v k)` as a double sum. -/
theorem spectralNormSq_sum {ev : ι → ℝ} (hev : ∀ i, 0 < ev i) (s : ℝ) {α : Type*} (t : Finset α)
    (v : α → H) (hv : ∀ k ∈ t, b.InSpectralSpace ev s (v k)) :
    b.spectralNormSq ev s (∑ k ∈ t, v k) = ∑ k ∈ t, ∑ j ∈ t, b.spectralInner ev s (v k) (v j) := by
  have hterm (k j : α) (hk : k ∈ t) (hj : j ∈ t) :
      Summable fun i ↦ (ev i) ^ s * b.repr (v k) i * b.repr (v j) i := by
    simpa [show (s + s) / 2 = s by ring] using
      (b.abs_spectralInner_le hev s s (hv k hk) (hv j hj)).1
  have hrew (i : ι) : (ev i) ^ s * (b.repr (∑ k ∈ t, v k) i) ^ 2 =
      ∑ k ∈ t, ∑ j ∈ t, (ev i) ^ s * b.repr (v k) i * b.repr (v j) i := by
    rw [show b.repr (∑ k ∈ t, v k) i = ∑ k ∈ t, b.repr (v k) i by
      rw [map_sum, lp.coeFn_sum, Finset.sum_apply], sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [b.spectralNormSq_def]; simp_rw [hrew]
  rw [Summable.tsum_finsetSum fun k hk ↦ summable_sum fun j hj ↦ hterm k j hk hj]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [Summable.tsum_finsetSum fun j hj ↦ hterm k j hk hj]; rfl

/-- Duality bound `|⟪x, y⟫_ℝ| ≤ ‖x‖_{H^{-s}} * ‖y‖_{H^s}` for `x ∈ H^{-s}` and `y ∈ H^s`. -/
theorem abs_inner_le_spectralNorm_neg_mul {ev : ι → ℝ} (hev : ∀ i, 0 < ev i) (s : ℝ) {x y : H}
    (hx : b.InSpectralSpace ev (-s) x) (hy : b.InSpectralSpace ev s y) :
    |⟪x, y⟫_ℝ| ≤ b.spectralNorm ev (-s) x * b.spectralNorm ev s y := by
  simpa [show (-s + s) / 2 = 0 by ring, b.spectralInner_zero_exp] using
    (b.abs_spectralInner_le hev (-s) s hx hy).2

/-- Exact Riesz–Hilbert-scale duality for `H^{-s}` (`s ≥ 0`, `ev ≥ c > 0`). -/
theorem spectralNorm_neg_eq_sSup_inner_div {ev : ι → ℝ} (hev : ∀ i, 0 < ev i) {c : ℝ} (hc : 0 < c)
    (hge : ∀ i, c ≤ ev i) {s : ℝ} (hs : 0 ≤ s) (u : H) :
    b.spectralNorm ev (-s) u = sSup {r : ℝ | ∃ v : H, v ≠ 0 ∧ b.InSpectralSpace ev s v ∧
      r = ⟪u, v⟫_ℝ / b.spectralNorm ev s v} := by
  have hu_neg := b.inSpectralSpace_of_le hc hge (by linarith : -s ≤ 0)
    (b.inSpectralSpace_zero_exp ev u)
  have hpos {v : H} (hv : v ≠ 0) (hvs : b.InSpectralSpace ev s v) : 0 < b.spectralNorm ev s v := by
    have hle := b.spectralNorm_le_of_le hc hge hs hvs; rw [b.spectralNorm_zero_exp] at hle
    by_contra hnp; rw [le_antisymm (not_lt.1 hnp) (b.spectralNorm_nonneg _ _ _), mul_zero] at hle
    linarith [norm_pos_iff.2 hv]
  by_cases hu0 : u = 0
  · subst hu0; rw [b.spectralNorm_zero]; symm
    by_cases hnt : ∃ v : H, v ≠ 0 ∧ b.InSpectralSpace ev s v
    · obtain ⟨v, hv, hvs⟩ := hnt
      exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨0, v, hv, hvs, by simp⟩
        (by rintro _ ⟨_, _, _, rfl⟩; simp) (fun r hr ↦ ⟨0, ⟨v, hv, hvs, by simp⟩, hr⟩)
    · rw [show {r : ℝ | ∃ v : H, v ≠ 0 ∧ b.InSpectralSpace ev s v ∧
          r = ⟪(0 : H), v⟫_ℝ / b.spectralNorm ev s v} = ∅ by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨v, hv, hvs, _⟩; exact hnt ⟨v, hv, hvs⟩, Real.sSup_empty]
  · have hbd := HilbertBasis.bounded_rpow_of_le_zero hc hge (by linarith : -s ≤ 0)
    let v := b.spectralPow ev (-s) hbd u
    have hvs : b.InSpectralSpace ev s v := (b.inSpectralSpace_iff ev s v).2 <|
      ((b.inSpectralSpace_iff ev (-s) u).1 hu_neg).congr fun i ↦ by
        rw [b.repr_spectralPow, mul_pow, rpow_sq_eq (hev i).le, ← mul_assoc,
          ← Real.rpow_add (hev i)]; congr 2; ring
    have hv_norm : b.spectralNorm ev s v = b.spectralNorm ev (-s) u := by
      rw [b.spectralNorm_spectralPow_neg_eq hev s s hbd u]; congr 1; ring
    have hv_inner : ⟪u, v⟫_ℝ = (b.spectralNorm ev (-s) u) ^ 2 := by
      rw [real_inner_comm]; dsimp [v]
      rw [b.spectralPow_def, b.inner_spectralMultiplier,
        b.spectralNorm_sq (fun i ↦ (hev i).le), b.spectralNormSq_def]
      exact tsum_congr fun _ ↦ by ring
    have hv_ne : v ≠ 0 := fun hv0 ↦ hu0 <| b.repr.injective <| lp.ext <| funext fun i ↦ by
      have h0 : b.spectralNormSq ev (-s) u = 0 := by
        rw [← b.spectralNorm_sq (fun j ↦ (hev j).le), ← hv_norm, hv0, b.spectralNorm_zero,
          zero_pow two_ne_zero]
      have hi := h0 ▸ b.spectralNormSq_def ev (-s) u ▸ ((b.inSpectralSpace_iff ev (-s) u).1
        hu_neg).le_tsum i fun j _ ↦ mul_nonneg (Real.rpow_nonneg (hev j).le _) (sq_nonneg _)
      simpa using sq_eq_zero_iff.1
        (by nlinarith [Real.rpow_pos_of_pos (hev i) (-s), sq_nonneg (b.repr u i)])
    have hmem : b.spectralNorm ev (-s) u ∈ {r : ℝ | ∃ w : H, w ≠ 0 ∧ b.InSpectralSpace ev s w ∧
        r = ⟪u, w⟫_ℝ / b.spectralNorm ev s w} := ⟨v, hv_ne, hvs, by
      rw [hv_inner, hv_norm, sq, mul_div_cancel_right₀ _ (hv_norm ▸ hpos hv_ne hvs).ne']⟩
    exact (csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, hmem⟩
      (by rintro _ ⟨w, hw, hws, rfl⟩; rw [div_le_iff₀ (hpos hw hws)]
          exact (le_abs_self _).trans (b.abs_inner_le_spectralNorm_neg_mul hev s hu_neg hws))
      (fun r hr ↦ ⟨_, hmem, hr⟩)).symm
end SpectralInnerAndDuality
end HilbertBasis

/-! ### 3. Detail Projections, Bernstein Interpolation, and Strengthened Cauchy–Schwarz -/

section MultiscaleNormEquivalence

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Multiscale detail projection `Q 0 = P 0`, `Q (k + 1) = P (k + 1) - P k`. -/
def multiscaleDetail (P : ℕ → H →L[ℝ] H) : ℕ → H →L[ℝ] H
  | 0 => P 0
  | k + 1 => P (k + 1) - P k

theorem multiscaleDetail_zero (P : ℕ → H →L[ℝ] H) : multiscaleDetail P 0 = P 0 := (rfl)

theorem multiscaleDetail_succ (P : ℕ → H →L[ℝ] H) (k : ℕ) :
    multiscaleDetail P (k + 1) = P (k + 1) - P k := (rfl)

@[simp, grind =] theorem multiscaleDetail_zero_apply (P : ℕ → H →L[ℝ] H) (x : H) :
    multiscaleDetail P 0 x = P 0 x := (rfl)

@[simp, grind =] theorem multiscaleDetail_succ_apply (P : ℕ → H →L[ℝ] H) (k : ℕ) (x : H) :
    multiscaleDetail P (k + 1) x = P (k + 1) x - P k x := (rfl)

/-- Telescoping identity: `∑ k ∈ range (N + 1), multiscaleDetail P k x = P N x`. -/
theorem sum_multiscaleDetail (P : ℕ → H →L[ℝ] H) (N : ℕ) (x : H) :
    ∑ k ∈ Finset.range (N + 1), multiscaleDetail P k x = P N x := by
  induction N with
  | zero => simp [multiscaleDetail_zero_apply]
  | succ n ih => rw [Finset.sum_range_succ, ih, multiscaleDetail_succ_apply, add_sub_cancel]

section ScaleAndProjections

variable {b : HilbertBasis ι ℝ H} {ev : ι → ℝ} {c : ℝ}
  {V : ℕ → Submodule ℝ H} {P : ℕ → H →L[ℝ] H} {ρ γ C_B C_J : ℝ}
  (hev : ∀ i, 0 < ev i) (hc : 0 < c) (hge : ∀ i, c ≤ ev i)
  (hV : Monotone V) (hP_ran : ∀ k x, P k x ∈ V k)
  (hP_id : ∀ k, ∀ v ∈ V k, P k v = v) (hP_sym : ∀ k x y, ⟪P k x, y⟫_ℝ = ⟪x, P k y⟫_ℝ)
  (hρ : 1 < ρ) (hγ : 0 < γ) (hCB : 0 ≤ C_B) (hCJ : 0 ≤ C_J)
  (hV_mem : ∀ k, ∀ v ∈ V k, b.InSpectralSpace ev γ v)
  (hBern : ∀ k, ∀ v ∈ V k, b.spectralNorm ev γ v ≤ C_B * ρ ^ ((k : ℝ) * γ) * ‖v‖)
  (hJack : ∀ k, ∀ v, b.InSpectralSpace ev γ v →
    ‖v - P k v‖ ≤ C_J * ρ ^ (-(k : ℝ) * γ) * b.spectralNorm ev γ v)

include hP_ran hP_id hP_sym in
private lemma orthProj_norm_le (k : ℕ) (x : H) : ‖P k x‖ ≤ ‖x‖ ∧ ‖x - P k x‖ ≤ ‖x‖ := by
  have h1 : ⟪P k x, x - P k x⟫_ℝ = 0 := by
    rw [inner_sub_right, hP_sym k x (P k x), hP_id k (P k x) (hP_ran k x),
      real_inner_comm, sub_self]
  have h2 : ‖x‖ ^ 2 = ‖P k x‖ ^ 2 + ‖x - P k x‖ ^ 2 := by
    conv_lhs => rw [show x = P k x + (x - P k x) by abel]
    rw [norm_add_sq_real, h1]; ring
  exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) (by nlinarith [sq_nonneg ‖x - P k x‖]),
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) (by nlinarith [sq_nonneg ‖P k x‖])⟩

include hV hP_ran in
private lemma multiscaleDetail_mem (k : ℕ) (x : H) : multiscaleDetail P k x ∈ V k := by
  cases k with
  | zero => exact hP_ran 0 x
  | succ m => exact (V (m + 1)).sub_mem (hP_ran (m + 1) x) (hV (Nat.le_succ m) (hP_ran m x))

include hV hP_id hP_sym in
private lemma inner_multiscaleDetail_succ_orth {j : ℕ} (hj : j > 0) (u : H)
    {w : H} (hw : w ∈ V (j - 1)) : ⟪w, multiscaleDetail P j u⟫_ℝ = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [multiscaleDetail_succ_apply, inner_sub_right, ← hP_sym (m + 1), ← hP_sym m,
    hP_id (m + 1) w (hV (Nat.le_succ m) hw), hP_id m w hw, sub_self]

include hV hP_ran hP_id hP_sym in
private lemma norm_sq_multiscaleDetail_succ_le (j : ℕ) (u : H) :
    ‖multiscaleDetail P (j + 1) u‖ ^ 2 ≤ ‖u - P j u‖ ^ 2 := by
  have horth : ⟪multiscaleDetail P (j + 1) u, u - P (j + 1) u⟫_ℝ = 0 := by
    rw [inner_sub_right, ← hP_sym (j + 1),
      hP_id (j + 1) _ (multiscaleDetail_mem hV hP_ran (j + 1) u), sub_self]
  have hpyth : ‖u - P j u‖ ^ 2 = ‖multiscaleDetail P (j + 1) u‖ ^ 2 + ‖u - P (j + 1) u‖ ^ 2 := by
    conv_lhs => rw [show u - P j u = multiscaleDetail P (j + 1) u + (u - P (j + 1) u) by
      rw [multiscaleDetail_succ_apply]; abel]
    rw [norm_add_sq_real, horth]; ring
  nlinarith [sq_nonneg ‖u - P (j + 1) u‖]

include hV hP_ran hP_id hP_sym in
/-- Detail projections of nested orthogonal projections are pairwise orthogonal. -/
theorem inner_multiscaleDetail_eq_zero {k j : ℕ} (hkj : k ≠ j) (x y : H) :
    ⟪multiscaleDetail P k x, multiscaleDetail P j y⟫_ℝ = 0 := by
  wlog hlt : k < j generalizing k j x y
  · rw [real_inner_comm]; exact this hkj.symm y x (lt_of_le_of_ne (not_lt.1 hlt) hkj.symm)
  exact inner_multiscaleDetail_succ_orth hV hP_id hP_sym (by omega) y
    (hV (by omega) (multiscaleDetail_mem hV hP_ran k x))

include hV hP_ran hP_id hP_sym in
/-- Finite Parseval identity (`s = 0`): `‖P N u‖^2 = ∑ k ∈ range (N + 1), ‖Q_k u‖^2`. -/
theorem norm_sq_proj_eq_sum_detail (N : ℕ) (u : H) :
    ‖P N u‖ ^ 2 = ∑ k ∈ Finset.range (N + 1), ‖multiscaleDetail P k u‖ ^ 2 := by
  rw [← sum_multiscaleDetail P N u, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inner_sum, Finset.sum_eq_single k (fun j _ hjk ↦
    inner_multiscaleDetail_eq_zero hV hP_ran hP_id hP_sym hjk.symm u u) (fun h ↦ (h hk).elim),
    real_inner_self_eq_norm_sq]

include hV hP_ran hP_id hP_sym in
/-- Infinite Parseval identity (`s = 0`): if `P_N u → u`, then `‖u‖^2 = ∑' k, ‖Q_k u‖^2`. -/
theorem norm_sq_eq_tsum_detail {u : H} (htend : Tendsto (fun N ↦ P N u) atTop (𝓝 u)) :
    Summable (fun k ↦ ‖multiscaleDetail P k u‖ ^ 2) ∧
      ‖u‖ ^ 2 = ∑' k, ‖multiscaleDetail P k u‖ ^ 2 := by
  have hsumm : Summable fun k ↦ ‖multiscaleDetail P k u‖ ^ 2 :=
    summable_of_sum_range_le (c := ‖u‖ ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ by
      cases N with
      | zero => simp
      | succ m =>
        rw [← norm_sq_proj_eq_sum_detail hV hP_ran hP_id hP_sym m u]
        exact pow_le_pow_left₀ (norm_nonneg _) (orthProj_norm_le hP_ran hP_id hP_sym m u).1 2
  have heq := funext fun N ↦ (norm_sq_proj_eq_sum_detail hV hP_ran hP_id hP_sym N u).symm
  exact ⟨hsumm, tendsto_nhds_unique (htend.norm.pow 2)
    (heq ▸ (hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))⟩

include hev hρ hγ hCB hV_mem hBern in
/-- Bernstein interpolation: for `s ∈ [0, γ]` and `v ∈ V k`, `v ∈ H^s` and
`‖v‖_{H^s} ≤ C_B^(s / γ) * ρ^(k * s) * ‖v‖`. -/
theorem bernstein_interp {s : ℝ} (hs0 : 0 ≤ s) (hsγ : s ≤ γ) (k : ℕ) {v : H} (hv : v ∈ V k) :
    b.InSpectralSpace ev s v ∧
      b.spectralNorm ev s v ≤ C_B ^ (s / γ) * ρ ^ ((k : ℝ) * s) * ‖v‖ := by
  set θ := s / γ
  have hθ0 : 0 ≤ θ := div_nonneg hs0 hγ.le
  have hθ1 : θ ≤ 1 := (div_le_one hγ).2 hsγ
  have hsexp : (1 - θ) * 0 + θ * γ = s := by dsimp [θ]; field_simp [hγ.ne']; ring
  have hρ0 : 0 < ρ := by linarith
  refine ⟨hsexp ▸ b.inSpectralSpace_interp hev hθ0 hθ1 (b.inSpectralSpace_zero_exp ev v)
    (hV_mem k v hv), ?_⟩
  have hinterp := b.spectralNorm_interp_le hev hθ0 hθ1 (b.inSpectralSpace_zero_exp ev v)
    (hV_mem k v hv)
  rw [hsexp, b.spectralNorm_zero_exp] at hinterp
  refine (hinterp.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (b.spectralNorm_nonneg _ _ _) (hBern k v hv) hθ0)
    (Real.rpow_nonneg (norm_nonneg v) _))).trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg hCB (by positivity)) (norm_nonneg v),
    Real.mul_rpow hCB (by positivity), ← Real.rpow_mul hρ0.le,
    show (k : ℝ) * γ * θ = (k : ℝ) * s by dsimp [θ]; field_simp [hγ.ne']]
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0, mul_zero]; by_cases hθ_eq : θ = 0 <;> simp [hθ_eq]
  · rw [show ‖v‖ ^ (1 - θ) * (C_B ^ θ * ρ ^ ((k : ℝ) * s) * ‖v‖ ^ θ) =
      C_B ^ θ * ρ ^ ((k : ℝ) * s) * (‖v‖ ^ (1 - θ) * ‖v‖ ^ θ) by ring,
      ← Real.rpow_add (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)), sub_add_cancel, Real.rpow_one]

include hev hP_ran hρ hCJ hJack in
private lemma spectralNorm_neg_le_of_orth {j : ℕ} (hj : 0 < j) {vj : H}
    (horth : ∀ w ∈ V (j - 1), ⟪w, vj⟫_ℝ = 0) :
    b.InSpectralSpace ev (-γ) vj ∧
      b.spectralNorm ev (-γ) vj ≤ C_J * ρ ^ γ * ρ ^ (-(j : ℝ) * γ) * ‖vj‖ := by
  classical
  have hρ0 : 0 < ρ := by linarith
  have hfin (F : Finset ι) : ∑ i ∈ F, (ev i) ^ (-γ) * (b.repr vj i) ^ 2 ≤
      (C_J * ρ ^ (-((j - 1 : ℕ) : ℝ) * γ) * ‖vj‖) ^ 2 := by
    let w : H := ∑ i ∈ F, ((ev i) ^ (-γ) * b.repr vj i) • b i
    have hw_mem : b.InSpectralSpace ev γ w := Finset.sum_induction _ (b.InSpectralSpace ev γ)
      (fun _ _ ha hb ↦ b.inSpectralSpace_add (fun i ↦ (hev i).le) γ ha hb)
      (b.inSpectralSpace_zero ev γ)
      (fun i _ ↦ b.inSpectralSpace_smul ev γ _ (b.inSpectralSpace_basis ev γ i))
    have hw_repr (i : ι) : b.repr w i = if i ∈ F then (ev i) ^ (-γ) * b.repr vj i else 0 := by
      dsimp [w]; rw [map_sum]
      simp only [lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, b.repr_self, lp.single_apply, Pi.single_apply]
      split_ifs with hi
      · rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h.symm]) (fun h ↦ (h hi).elim)]; simp
      · exact Finset.sum_eq_zero fun k hk ↦ by simp [show i ≠ k from fun h ↦ hi (h ▸ hk)]
    set S := ∑ i ∈ F, (ev i) ^ (-γ) * (b.repr vj i) ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (hev i).le _) (sq_nonneg _)
    have hinner : ⟪w, vj⟫_ℝ = S := by
      rw [← b.spectralInner_zero_exp ev, b.spectralInner_def,
        tsum_eq_sum (s := F) fun i hi ↦ by simp [hw_repr i, hi]]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hw_repr i, hi, sq, mul_assoc]
    have hnorm_w : b.spectralNormSq ev γ w = S := by
      rw [b.spectralNormSq_def, tsum_eq_sum (s := F) fun i hi ↦ by simp [hw_repr i, hi]]
      exact Finset.sum_congr rfl fun i hi ↦ by
        simp only [hw_repr i, hi, ↓reduceIte, mul_pow, rpow_sq_eq (hev i).le, ← mul_assoc,
          ← Real.rpow_add (hev i)]; congr 2; ring
    have hpair : ⟪w, vj⟫_ℝ ≤ C_J * ρ ^ (-((j - 1 : ℕ) : ℝ) * γ) * b.spectralNorm ev γ w * ‖vj‖ := by
      rw [show ⟪w, vj⟫_ℝ = ⟪w - P (j - 1) w, vj⟫_ℝ by
        rw [inner_sub_left, horth _ (hP_ran (j - 1) w), sub_zero]]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hJack (j - 1) w hw_mem) (norm_nonneg vj))
    rw [hinner, b.spectralNorm_def, hnorm_w] at hpair
    by_cases hS0 : S = 0
    · rw [hS0]; positivity
    · exact (Real.sq_sqrt hS).symm.trans_le <| pow_le_pow_left₀ (Real.sqrt_nonneg S)
        (le_of_mul_le_mul_right (by rw [Real.mul_self_sqrt hS]; linarith)
          (Real.sqrt_pos.2 (lt_of_le_of_ne hS (Ne.symm hS0)))) 2
  have hmem := (b.inSpectralSpace_iff ev (-γ) vj).2 <|
    summable_of_sum_le (fun i ↦ mul_nonneg (Real.rpow_nonneg (hev i).le _) (sq_nonneg _)) hfin
  refine ⟨hmem, (show b.spectralNorm ev (-γ) vj ≤ C_J * ρ ^ (-((j - 1 : ℕ) : ℝ) * γ) * ‖vj‖ by
    rw [b.spectralNorm_def, b.spectralNormSq_def]
    exact Real.sqrt_le_iff.2 ⟨by positivity,
      ((b.inSpectralSpace_iff ev (-γ) vj).1 hmem).tsum_le_of_sum_le hfin⟩).trans_eq ?_⟩
  rw [Nat.cast_sub (Nat.succ_le_of_lt hj), Nat.cast_one, show ρ ^ (-((j : ℝ) - 1) * γ) =
    ρ ^ γ * ρ ^ (-(j : ℝ) * γ) by rw [← Real.rpow_add hρ0]; congr 1; ring]; ring

include hγ hCB in
private lemma cB_rpow_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    C_B ^ (a / γ) * C_B ^ (b / γ) = C_B ^ ((a + b) / γ) := by
  by_cases h0 : C_B = 0
  · subst h0; rw [Real.zero_rpow (div_pos ha hγ).ne', Real.zero_rpow (div_pos hb hγ).ne',
      Real.zero_rpow (div_pos (add_pos ha hb) hγ).ne', mul_zero]
  · rw [← Real.rpow_add (lt_of_le_of_ne hCB (Ne.symm h0))]; congr 1; ring

include hev hP_ran hρ hγ hCB hCJ hV_mem hBern hJack in
/-- Strengthened Cauchy–Schwarz inequality in orthogonal-detail form for `0 < s < γ`. -/
theorem strengthenedCauchySchwarz_detail {s : ℝ} (hs0 : 0 < s) (hsγ : s < γ) {k j : ℕ}
    (hkj : k ≤ j) {vk vj : H} (hvk : vk ∈ V k) (hvj : vj ∈ V j)
    (horth : j > 0 → ∀ w ∈ V (j - 1), ⟪w, vj⟫_ℝ = 0) :
    |b.spectralInner ev s vk vj| ≤
      max (C_B ^ (2 * s / γ)) (C_B * (C_J * ρ ^ γ) ^ ((γ - s) / γ) * C_B ^ (s / γ)) *
        ρ ^ (((k : ℝ) - j) * (γ - s)) * (ρ ^ ((k : ℝ) * s) * ‖vk‖) *
          (ρ ^ ((j : ℝ) * s) * ‖vj‖) := by
  have hρ0 : 0 < ρ := by linarith
  by_cases hkj_eq : k = j
  · subst hkj_eq
    have h1 := bernstein_interp hev hρ hγ hCB hV_mem hBern hs0.le hsγ.le k hvk
    have h2 := bernstein_interp hev hρ hγ hCB hV_mem hBern hs0.le hsγ.le k hvj
    have hcs := (b.abs_spectralInner_le hev s s h1.1 h2.1).2
    rw [show (s + s) / 2 = s by ring] at hcs
    have hcb := cB_rpow_mul hγ hCB hs0 hs0; rw [show (s + s) / γ = 2 * s / γ by ring] at hcb
    refine (hcs.trans <| (mul_le_mul h1.2 h2.2 (b.spectralNorm_nonneg _ _ _)
      (by positivity)).trans_eq (by
        calc _ = (C_B ^ (s / γ) * C_B ^ (s / γ)) * (ρ ^ ((k : ℝ) * s) * ‖vk‖) *
              (ρ ^ ((k : ℝ) * s) * ‖vj‖) := by ring
          _ = C_B ^ (2 * s / γ) * (ρ ^ ((k : ℝ) * s) * ‖vk‖) *
              (ρ ^ ((k : ℝ) * s) * ‖vj‖) := by rw [hcb])).trans ?_
    simp only [sub_self, zero_mul, Real.rpow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  · have hj_pos : 0 < j := by omega
    obtain ⟨hm, hnorm⟩ := spectralNorm_neg_le_of_orth hev hP_ran hρ hCJ hJack hj_pos (horth hj_pos)
    set θ := s / γ
    have hθ0 : 0 ≤ θ := (div_pos hs0 hγ).le
    have hθ1 : θ ≤ 1 := (div_le_one hγ).2 hsγ.le
    have h2s : (1 - θ) * (-γ) + θ * γ = 2 * s - γ := by dsimp [θ]; field_simp [hγ.ne']; ring
    have hvj_2s_mem := h2s ▸ b.inSpectralSpace_interp hev hθ0 hθ1 hm (hV_mem j vj hvj)
    have hvj_2s_norm : b.spectralNorm ev (2 * s - γ) vj ≤
        (C_J * ρ ^ γ) ^ ((γ - s) / γ) * C_B ^ (s / γ) * ρ ^ ((j : ℝ) * (2 * s - γ)) * ‖vj‖ := by
      have hi := b.spectralNorm_interp_le hev hθ0 hθ1 hm (hV_mem j vj hvj); rw [h2s] at hi
      refine (hi.trans (mul_le_mul
        (Real.rpow_le_rpow (b.spectralNorm_nonneg _ _ _) hnorm (sub_nonneg.2 hθ1))
        (Real.rpow_le_rpow (b.spectralNorm_nonneg _ _ _) (hBern j vj hvj) hθ0)
        (Real.rpow_nonneg (b.spectralNorm_nonneg _ _ _) _) (by positivity))).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (norm_nonneg vj),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (norm_nonneg vj), Real.mul_rpow hCB (by positivity),
        ← Real.rpow_mul hρ0.le, ← Real.rpow_mul hρ0.le,
        show (γ - s) / γ = 1 - θ by dsimp [θ]; field_simp [hγ.ne']]
      have hρe : ρ ^ (-(j : ℝ) * γ * (1 - θ)) * ρ ^ ((j : ℝ) * γ * θ) =
          ρ ^ ((j : ℝ) * (2 * s - γ)) := by
        rw [← Real.rpow_add hρ0]; congr 1; dsimp [θ]; field_simp [hγ.ne']; ring
      by_cases hvj0 : ‖vj‖ = 0
      · rw [hvj0, Real.zero_rpow (div_pos hs0 hγ).ne']; ring
      · calc _ = (C_J * ρ ^ γ) ^ (1 - θ) * C_B ^ θ * (ρ ^ (-(j : ℝ) * γ * (1 - θ)) *
              ρ ^ ((j : ℝ) * γ * θ)) * (‖vj‖ ^ (1 - θ) * ‖vj‖ ^ θ) := by ring
          _ = _ := by rw [hρe, ← Real.rpow_add (lt_of_le_of_ne (norm_nonneg vj) (Ne.symm hvj0)),
              sub_add_cancel, Real.rpow_one]
    have hcs := (b.abs_spectralInner_le hev γ (2 * s - γ) (hV_mem k vk hvk) hvj_2s_mem).2
    rw [show (γ + (2 * s - γ)) / 2 = s by ring] at hcs
    have hρc : ρ ^ ((k : ℝ) * γ) * ρ ^ ((j : ℝ) * (2 * s - γ)) =
        ρ ^ (((k : ℝ) - j) * (γ - s)) * ρ ^ ((k : ℝ) * s) * ρ ^ ((j : ℝ) * s) := by
      rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0, ← Real.rpow_add hρ0]; congr 1; ring
    refine ((hcs.trans (mul_le_mul (hBern k vk hvk) hvj_2s_norm
      (b.spectralNorm_nonneg _ _ _) (by positivity))).trans_eq <| by
        calc _ = (C_B * (C_J * ρ ^ γ) ^ ((γ - s) / γ) * C_B ^ (s / γ)) *
              (ρ ^ ((k : ℝ) * γ) * ρ ^ ((j : ℝ) * (2 * s - γ))) * ‖vk‖ * ‖vj‖ := by ring
          _ = _ := by rw [hρc]; ring).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (by positivity)) (by positivity)

include hev hρ hγ hCB hV_mem hBern in
/-- Strengthened Cauchy–Schwarz inequality in general subspace-sum form (without orthogonality). -/
theorem strengthenedCauchySchwarz_sum {s : ℝ} (hs0 : 0 < s) (hsγ : s < γ) (t : Finset ℕ)
    (v : ℕ → H) (hv : ∀ k ∈ t, v k ∈ V k) :
    let ε := min s (γ - s) / 2
    b.spectralNormSq ev s (∑ k ∈ t, v k) ≤
      C_B ^ (2 * s / γ) * ((1 + ρ ^ (-ε)) / (1 - ρ ^ (-ε))) *
        ∑ k ∈ t, ρ ^ (2 * (k : ℝ) * s) * ‖v k‖ ^ 2 := by
  intro ε
  have hρ0 : 0 < ρ := by linarith
  have hε0 : 0 < ε := half_pos (lt_min hs0 (sub_pos.2 hsγ))
  have hs_lo : 0 < s - ε := by dsimp [ε]; linarith [min_le_left s (γ - s)]
  have hs_hi : s + ε ≤ γ := by dsimp [ε]; linarith [min_le_right s (γ - s)]
  have hCB_eq := cB_rpow_mul hγ hCB hs_lo (by linarith : 0 < s + ε)
  rw [show (s - ε + (s + ε)) / γ = 2 * s / γ by ring] at hCB_eq
  rw [b.spectralNormSq_sum hev s t v fun k hk ↦
    (bernstein_interp hev hρ hγ hCB hV_mem hBern hs0.le hsγ.le k (hv k hk)).1]
  have hpair (k : ℕ) (hk : k ∈ t) (j : ℕ) (hj : j ∈ t) :
      b.spectralInner ev s (v k) (v j) ≤ C_B ^ (2 * s / γ) * (ρ ^ (-ε)) ^ Nat.dist k j *
        (ρ ^ ((k : ℝ) * s) * ‖v k‖) * (ρ ^ ((j : ℝ) * s) * ‖v j‖) := by
    wlog hkj : k ≤ j generalizing k j
    · rw [b.spectralInner_comm, Nat.dist_comm]
      exact (this j hj k hk (le_of_not_ge hkj)).trans_eq (by ring)
    have h1 := bernstein_interp hev hρ hγ hCB hV_mem hBern (by linarith) hs_hi k (hv k hk)
    have h2 := bernstein_interp hev hρ hγ hCB hV_mem hBern hs_lo.le (by linarith) j (hv j hj)
    have hcs := (b.abs_spectralInner_le hev (s + ε) (s - ε) h1.1 h2.1).2
    rw [show (s + ε + (s - ε)) / 2 = s by ring] at hcs
    have hρ_eq : ρ ^ ((k : ℝ) * (s + ε)) * ρ ^ ((j : ℝ) * (s - ε)) =
        (ρ ^ (-ε)) ^ Nat.dist k j * ρ ^ ((k : ℝ) * s) * ρ ^ ((j : ℝ) * s) := by
      rw [rpow_nat_pow_eq hρ0.le, Nat.dist_eq_sub_of_le hkj, Nat.cast_sub hkj,
        ← Real.rpow_add hρ0, ← Real.rpow_add hρ0, ← Real.rpow_add hρ0]; congr 1; ring
    exact ((le_abs_self _).trans hcs).trans <|
      (mul_le_mul h1.2 h2.2 (b.spectralNorm_nonneg _ _ _) (by positivity)).trans_eq <| by
        calc _ = (C_B ^ ((s - ε) / γ) * C_B ^ ((s + ε) / γ)) *
              (ρ ^ ((k : ℝ) * (s + ε)) * ρ ^ ((j : ℝ) * (s - ε))) * ‖v k‖ * ‖v j‖ := by ring
          _ = _ := by rw [hCB_eq, hρ_eq]; ring
  refine (sum_bilin_geometric_decay_le (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hρ (neg_lt_zero.2 hε0)) (Real.rpow_nonneg hCB _) t
    (a := fun k ↦ ρ ^ ((k : ℝ) * s) * ‖v k‖) (fun _ ↦ by positivity) hpair).trans_eq ?_
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [mul_pow, rpow_sq_eq hρ0.le]; congr 2; ring)

/-! ### 4. Dahmen–Stevenson / Oswald Multiscale and Tail-Projection Norm Equivalences -/

private lemma sum_dyadic_min_le {ρ s γ lam : ℝ} (hρ : 1 < ρ) (hs0 : 0 < s) (hsγ : s < γ)
    (hlam : 0 < lam) (M : ℕ) :
    ∑ k ∈ Finset.range M, ρ ^ (2 * (k : ℝ) * s) * min 1 (lam ^ γ * ρ ^ (-2 * (k : ℝ) * γ)) ≤
      (ρ ^ (2 * s) / (ρ ^ (2 * s) - 1) + 1 / (1 - ρ ^ (-2 * (γ - s)))) * lam ^ s := by
  have hρ0 : 0 < ρ := by linarith
  classical
  let A := (Finset.range M).filter fun k : ℕ ↦ ρ ^ (2 * (k : ℝ)) ≤ lam
  let B := (Finset.range M).filter fun k : ℕ ↦ ¬ ρ ^ (2 * (k : ℝ)) ≤ lam
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun k : ℕ ↦ ρ ^ (2 * (k : ℝ)) ≤ lam)]
  have hA : ∑ k ∈ A, ρ ^ (2 * (k : ℝ) * s) * min 1 (lam ^ γ * ρ ^ (-2 * (k : ℝ) * γ)) ≤
      ρ ^ (2 * s) / (ρ ^ (2 * s) - 1) * lam ^ s := by
    have hq : 1 < ρ ^ (2 * s) := Real.one_lt_rpow hρ (by linarith)
    by_cases hAne : A.Nonempty
    · let m := A.max' hAne
      have h1 : ∑ k ∈ A, ρ ^ (2 * (k : ℝ) * s) * min 1 (lam ^ γ * ρ ^ (-2 * (k : ℝ) * γ)) ≤
          ∑ k ∈ Finset.range (m + 1), (ρ ^ (2 * s)) ^ k :=
        (Finset.sum_le_sum fun _ _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
          <| (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.2
            (Nat.lt_succ_of_le (A.le_max' k hk))) fun _ _ _ ↦ by positivity).trans_eq <|
            Finset.sum_congr rfl fun _ _ ↦ by rw [rpow_nat_pow_eq hρ0.le]; congr 1; ring
      have hgeom : ∑ k ∈ Finset.range (m + 1), (ρ ^ (2 * s)) ^ k ≤
          ρ ^ (2 * s) / (ρ ^ (2 * s) - 1) * (ρ ^ (2 * s)) ^ m := by
        rw [geom_sum_eq hq.ne']
        exact (div_le_div_of_nonneg_right (show (ρ ^ (2 * s)) ^ (m + 1) - 1 ≤
          ρ ^ (2 * s) * (ρ ^ (2 * s)) ^ m by rw [pow_succ']; linarith)
          (sub_pos.2 hq).le).trans_eq (by ring)
      have hpow : (ρ ^ (2 * s)) ^ m ≤ lam ^ s := by
        rw [rpow_nat_pow_eq hρ0.le, show (m : ℝ) * (2 * s) = 2 * (m : ℝ) * s by ring,
          Real.rpow_mul hρ0.le]
        exact Real.rpow_le_rpow (by positivity) (Finset.mem_filter.1 (A.max'_mem hAne)).2 hs0.le
      exact h1.trans <| hgeom.trans <| mul_le_mul_of_nonneg_left hpow
        (div_nonneg (by positivity) (sub_pos.2 hq).le)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hAne, Finset.sum_empty]
      exact mul_nonneg (div_nonneg (by positivity) (sub_pos.2 hq).le) (by positivity)
  have hB : ∑ k ∈ B, ρ ^ (2 * (k : ℝ) * s) * min 1 (lam ^ γ * ρ ^ (-2 * (k : ℝ) * γ)) ≤
      1 / (1 - ρ ^ (-2 * (γ - s))) * lam ^ s := by
    set q := ρ ^ (-2 * (γ - s))
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hρ (by linarith)
    by_cases hBne : B.Nonempty
    · let n := B.min' hBne
      have hterm (k : ℕ) (hk : k ∈ B) :
          ρ ^ (2 * (k : ℝ) * s) * min 1 (lam ^ γ * ρ ^ (-2 * (k : ℝ) * γ)) ≤
            lam ^ γ * ρ ^ (-2 * (n : ℝ) * (γ - s)) * q ^ (k - n) :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq <| by
          rw [mul_left_comm, show ρ ^ (2 * (k : ℝ) * s) * ρ ^ (-2 * (k : ℝ) * γ) =
            ρ ^ (-2 * (n : ℝ) * (γ - s)) * q ^ (k - n) by
              dsimp [q]; rw [rpow_nat_pow_eq hρ0.le, Nat.cast_sub (B.min'_le k hk),
                ← Real.rpow_add hρ0, ← Real.rpow_add hρ0]; congr 1; ring]; ring
      have hsum_q : ∑ k ∈ B, q ^ (k - n) ≤ (1 - q)⁻¹ := by
        rw [← (Finset.sum_image (f := fun d ↦ q ^ d) (g := fun k ↦ k - n) fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := B.min'_le k₁ hk₁; have := B.min'_le k₂ hk₂; dsimp only at h; omega),
          ← tsum_geometric_of_lt_one hq0 hq1]
        exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hq0 _
      have hfac : lam ^ γ * ρ ^ (-2 * (n : ℝ) * (γ - s)) ≤ lam ^ s := by
        have h1 := Real.rpow_le_rpow_of_nonpos hlam
          (lt_of_not_ge (Finset.mem_filter.1 (B.min'_mem hBne)).2).le (by linarith : -(γ - s) ≤ 0)
        rw [← Real.rpow_mul hρ0.le, show 2 * (n : ℝ) * -(γ - s) = -2 * (n : ℝ) * (γ - s) by ring]
          at h1
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq <| by
          rw [← Real.rpow_add hlam]; congr 1; ring
      refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum_q (by positivity)).trans <|
        (mul_le_mul_of_nonneg_right hfac (inv_nonneg.2 (sub_pos.2 hq1).le)).trans_eq
          (by rw [one_div, mul_comm])
    · rw [Finset.not_nonempty_iff_eq_empty.1 hBne, Finset.sum_empty]
      exact mul_nonneg (div_nonneg zero_le_one (sub_pos.2 hq1).le) (by positivity)
  linarith

variable {s : ℝ} (hs0 : 0 < s) (hsγ : s < γ)

include hev in
private lemma summable_min_repr_sq {ρ' : ℝ} (hρ0 : 0 < ρ') (j : ℕ) (u : H) :
    Summable fun i ↦ min 1 ((ev i) ^ γ * ρ' ^ (-2 * (j : ℝ) * γ)) * (b.repr u i) ^ 2 :=
  Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (le_min zero_le_one
    (mul_nonneg (Real.rpow_nonneg (hev i).le γ) (Real.rpow_nonneg hρ0.le _))) (sq_nonneg _))
    (fun _ ↦ mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)) (b.summable_repr_sq u)

include hev hP_ran hP_id hP_sym hρ hJack in
private lemma tail_proj_spectral_le (j : ℕ) (u : H) :
    ‖u - P j u‖ ^ 2 ≤ 2 * max 1 (C_J ^ 2) *
      ∑' i, min 1 ((ev i) ^ γ * ρ ^ (-2 * (j : ℝ) * γ)) * (b.repr u i) ^ 2 := by
  have hρ0 : 0 < ρ := by linarith
  set t := ρ ^ (-(j : ℝ) * γ)
  have ht : 0 < t := Real.rpow_pos_of_pos hρ0 _
  have ht2 : t ^ 2 = ρ ^ (-2 * (j : ℝ) * γ) := by dsimp [t]; rw [rpow_sq_eq hρ0.le]; congr 1; ring
  let α : ι → ℝ := fun i ↦ t ^ 2 * (ev i) ^ γ / (1 + t ^ 2 * (ev i) ^ γ)
  let β : ι → ℝ := fun i ↦ 1 / (1 + t ^ 2 * (ev i) ^ γ)
  have hμ (i : ι) : 0 < t ^ 2 * (ev i) ^ γ :=
    mul_pos (sq_pos_of_pos ht) (Real.rpow_pos_of_pos (hev i) γ)
  have hα_bd : ∃ C, ∀ i, |α i| ≤ C := ⟨1, fun i ↦ by
    rw [abs_of_nonneg (div_nonneg (hμ i).le (by linarith [hμ i])), div_le_one (by linarith [hμ i])]
    linarith [hμ i]⟩
  have hβ_bd : ∃ C, ∀ i, |β i| ≤ C := ⟨1, fun i ↦ by
    rw [abs_of_nonneg (div_nonneg zero_le_one (by linarith [hμ i])),
      div_le_one (by linarith [hμ i])]; linarith [hμ i]⟩
  let v₀ := b.spectralMultiplier α hα_bd u
  let v₁ := b.spectralMultiplier β hβ_bd u
  have hsum_v : v₀ + v₁ = u := b.repr.injective <| lp.ext <| funext fun i ↦ by
    simp only [v₀, v₁, map_add, lp.coeFn_add, Pi.add_apply, b.repr_spectralMultiplier]
    dsimp [α, β]; field_simp [(by linarith [hμ i] : 1 + t ^ 2 * (ev i) ^ γ ≠ 0)]; ring
  have hv₁_mem : b.InSpectralSpace ev γ v₁ := (b.inSpectralSpace_iff ev γ v₁).2 <|
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (Real.rpow_nonneg (hev i).le γ) (sq_nonneg _))
      (fun i ↦ by
        simp only [v₁, b.repr_spectralMultiplier, mul_pow, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have := Real.rpow_pos_of_pos (hev i) γ
        dsimp [β]; rw [one_div, inv_pow, ← div_eq_mul_inv,
          div_le_iff₀ (sq_pos_of_pos (by positivity)), ← mul_le_mul_iff_right₀ (sq_pos_of_pos ht),
          mul_inv_cancel_left₀ (sq_pos_of_pos ht).ne']
        nlinarith [sq_nonneg (t ^ 2 * (ev i) ^ γ)]) ((b.summable_repr_sq u).mul_left (t ^ 2)⁻¹)
  have hsplit : ‖u - P j u‖ ^ 2 ≤
      2 * max 1 (C_J ^ 2) * (‖v₀‖ ^ 2 + t ^ 2 * b.spectralNormSq ev γ v₁) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (((show u - P j u = (v₀ - P j v₀) + (v₁ - P j v₁)
      by rw [← hsum_v, map_add]; abel) ▸ norm_add_le _ _).trans
      (add_le_add (orthProj_norm_le hP_ran hP_id hP_sym j v₀).2 (hJack j v₁ hv₁_mem))) 2
    have h2 : (‖v₀‖ + C_J * t * b.spectralNorm ev γ v₁) ^ 2 ≤
        2 * (‖v₀‖ ^ 2 + C_J ^ 2 * (t ^ 2 * b.spectralNormSq ev γ v₁)) := by
      rw [← b.spectralNorm_sq (fun i ↦ (hev i).le) γ v₁]
      nlinarith [sq_nonneg (‖v₀‖ - C_J * t * b.spectralNorm ev γ v₁)]
    nlinarith [sq_nonneg ‖v₀‖, mul_nonneg (sq_nonneg t)
      (b.spectralNormSq_nonneg (fun i ↦ (hev i).le) γ v₁),
      le_max_left (1 : ℝ) (C_J ^ 2), le_max_right (1 : ℝ) (C_J ^ 2)]
  have hs0' : Summable fun i ↦ (α i) ^ 2 * (b.repr u i) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ mul_le_of_le_one_left (sq_nonneg _)
      (by nlinarith [(div_le_one (by linarith [hμ i])).2 (by linarith [hμ i] :
            t ^ 2 * (ev i) ^ γ ≤ 1 + t ^ 2 * (ev i) ^ γ),
          div_nonneg (hμ i).le (by linarith [hμ i] : 0 ≤ 1 + t ^ 2 * (ev i) ^ γ)]))
      (b.summable_repr_sq u)
  have hs1 : Summable fun i ↦ t ^ 2 * (ev i) ^ γ * (β i) ^ 2 * (b.repr u i) ^ 2 :=
    (((b.inSpectralSpace_iff ev γ v₁).1 hv₁_mem).mul_left (t ^ 2)).congr fun i ↦ by
      simp only [v₁, b.repr_spectralMultiplier, mul_pow]; ring
  refine hsplit.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [b.norm_sq_spectralMultiplier α hα_bd u, b.spectralNormSq_def, ← tsum_mul_left,
    show (∑' i, t ^ 2 * ((ev i) ^ γ * (b.repr v₁ i) ^ 2)) =
      ∑' i, t ^ 2 * (ev i) ^ γ * (β i) ^ 2 * (b.repr u i) ^ 2 from
      tsum_congr fun i ↦ by simp only [v₁, b.repr_spectralMultiplier, mul_pow]; ring,
    ← hs0'.tsum_add hs1]
  refine (hs0'.add hs1).tsum_le_tsum (fun i ↦ ?_) (summable_min_repr_sq hev hρ0 j u)
  have hx := hμ i
  rw [show (α i) ^ 2 * (b.repr u i) ^ 2 + t ^ 2 * (ev i) ^ γ * (β i) ^ 2 * (b.repr u i) ^ 2 =
    (t ^ 2 * (ev i) ^ γ) / (1 + t ^ 2 * (ev i) ^ γ) * (b.repr u i) ^ 2 by
      dsimp [α, β]; field_simp [(by linarith : 1 + t ^ 2 * (ev i) ^ γ ≠ 0)]; ring]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← ht2, mul_comm ((ev i) ^ γ)]
  exact le_min ((div_le_one (by linarith)).2 (by linarith))
    ((div_le_iff₀ (by linarith)).2 (by nlinarith))

include hev hP_ran hP_id hP_sym hρ hJack hs0 hsγ in
/-- Weighted tail-projection bound for `u ∈ H^s` (`0 < s < γ`, positive weights `ev > 0`). -/
theorem tsum_tail_proj_le_spectralNormSq {u : H} (hu : b.InSpectralSpace ev s u) :
    let C_dyad := ρ ^ (2 * s) / (ρ ^ (2 * s) - 1) + 1 / (1 - ρ ^ (-2 * (γ - s)))
    Summable (fun j : ℕ ↦ ρ ^ (2 * (j : ℝ) * s) * ‖u - P j u‖ ^ 2) ∧
      ∑' j : ℕ, ρ ^ (2 * (j : ℝ) * s) * ‖u - P j u‖ ^ 2 ≤
        2 * max 1 (C_J ^ 2) * C_dyad * b.spectralNormSq ev s u := by
  intro C_dyad
  have hρ0 : 0 < ρ := by linarith
  have hfin (M : ℕ) : ∑ j ∈ Finset.range M, ρ ^ (2 * (j : ℝ) * s) * ‖u - P j u‖ ^ 2 ≤
      2 * max 1 (C_J ^ 2) * C_dyad * b.spectralNormSq ev s u := by
    have hmin (j : ℕ) : Summable fun i ↦
        ρ ^ (2 * (j : ℝ) * s) * min 1 ((ev i) ^ γ * ρ ^ (-2 * (j : ℝ) * γ)) * (b.repr u i) ^ 2 :=
      ((summable_min_repr_sq hev hρ0 j u).mul_left (ρ ^ (2 * (j : ℝ) * s))).congr fun _ ↦ by ring
    calc ∑ j ∈ Finset.range M, ρ ^ (2 * (j : ℝ) * s) * ‖u - P j u‖ ^ 2
        ≤ ∑ j ∈ Finset.range M, ρ ^ (2 * (j : ℝ) * s) * (2 * max 1 (C_J ^ 2) *
            ∑' i, min 1 ((ev i) ^ γ * ρ ^ (-2 * (j : ℝ) * γ)) * (b.repr u i) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (tail_proj_spectral_le hev hP_ran hP_id hP_sym hρ hJack j u) (by positivity)
      _ = 2 * max 1 (C_J ^ 2) * ∑ j ∈ Finset.range M, ∑' i,
            ρ ^ (2 * (j : ℝ) * s) * min 1 ((ev i) ^ γ * ρ ^ (-2 * (j : ℝ) * γ)) *
              (b.repr u i) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, mul_comm (ρ ^ (2 * (j : ℝ) * s)), mul_assoc, ← tsum_mul_left]
          exact congrArg _ (tsum_congr fun _ ↦ by ring)
      _ = 2 * max 1 (C_J ^ 2) * ∑' i, (∑ j ∈ Finset.range M,
            ρ ^ (2 * (j : ℝ) * s) * min 1 ((ev i) ^ γ * ρ ^ (-2 * (j : ℝ) * γ))) *
              (b.repr u i) ^ 2 := by
          rw [← Summable.tsum_finsetSum (fun j _ ↦ hmin j)]
          exact congrArg _ (tsum_congr fun _ ↦ (Finset.sum_mul _ _ _).symm)
      _ ≤ 2 * max 1 (C_J ^ 2) * ∑' i, C_dyad * ((ev i) ^ s * (b.repr u i) ^ 2) :=
          mul_le_mul_of_nonneg_left (((summable_sum fun j _ ↦ hmin j).congr fun _ ↦
            (Finset.sum_mul _ _ _).symm).tsum_le_tsum (fun i ↦ by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (sum_dyadic_min_le hρ hs0 hsγ (hev i) M)
                (sq_nonneg _)) (((b.inSpectralSpace_iff ev s u).1 hu).mul_left C_dyad))
            (by positivity)
      _ = 2 * max 1 (C_J ^ 2) * C_dyad * b.spectralNormSq ev s u := by
          rw [tsum_mul_left, b.spectralNormSq_def]; ring
  have hsumm := summable_of_sum_range_le (fun _ ↦ by positivity) hfin
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hfin⟩

include hc hge hP_ran hP_id hP_sym in
private lemma norm_sq_proj_zero_le (hs0' : 0 ≤ s) {u : H} (hu : b.InSpectralSpace ev s u) :
    ‖P 0 u‖ ^ 2 ≤ c ^ (-s) * b.spectralNormSq ev s u := by
  have hsc := pow_le_pow_left₀ (norm_nonneg u)
    (by simpa [b.spectralNorm_zero_exp] using b.spectralNorm_le_of_le hc hge hs0' hu) 2
  rw [mul_pow, b.spectralNorm_sq (fun i ↦ hc.le.trans (hge i)), rpow_sq_eq hc.le,
    show 2 * (-s / 2) = -s by ring] at hsc
  exact (pow_le_pow_left₀ (norm_nonneg _) (orthProj_norm_le hP_ran hP_id hP_sym 0 u).1 2).trans hsc

include hV hP_ran hP_id hP_sym hρ in
private lemma rpow_succ_detail_le (u : H) (j : ℕ) :
    ρ ^ (2 * ((j + 1 : ℕ) : ℝ) * s) * ‖multiscaleDetail P (j + 1) u‖ ^ 2 ≤
      ρ ^ (2 * s) * (ρ ^ (2 * (j : ℝ) * s) * ‖u - P j u‖ ^ 2) := by
  have hρ0 : 0 < ρ := by linarith
  rw [show ρ ^ (2 * ((j + 1 : ℕ) : ℝ) * s) = ρ ^ (2 * s) * ρ ^ (2 * (j : ℝ) * s) by
    rw [← Real.rpow_add hρ0]; push_cast; congr 1; ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (norm_sq_multiscaleDetail_succ_le hV hP_ran hP_id hP_sym j u) (by positivity)) (by positivity)

include hc hρ hs0 hsγ in
private lemma k_pos_of_dyad {a : ℝ} (ha : 0 < a) :
    0 < c ^ (-s) + 2 * max 1 (C_J ^ 2) * a *
      (ρ ^ (2 * s) / (ρ ^ (2 * s) - 1) + 1 / (1 - ρ ^ (-2 * (γ - s)))) := by
  have hρ0 : 0 < ρ := by linarith
  have := sub_pos.2 (Real.one_lt_rpow hρ (by linarith : 0 < 2 * s))
  have := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hρ (by linarith : -2 * (γ - s) < 0))
  have : 0 < max (1 : ℝ) (C_J ^ 2) := lt_max_of_lt_left one_pos
  positivity

include hρ hCB hsγ in
private lemma c2_nonneg :
    0 ≤ max (C_B ^ (2 * s / γ)) (C_B * (C_J * ρ ^ γ) ^ ((γ - s) / γ) * C_B ^ (s / γ)) *
      ((1 + ρ ^ (-(γ - s))) / (1 - ρ ^ (-(γ - s)))) := by
  have hρ0 : 0 < ρ := by linarith
  exact mul_nonneg ((Real.rpow_nonneg hCB _).trans (le_max_left _ _))
    (div_nonneg (by linarith [Real.rpow_nonneg hρ0.le (-(γ - s))])
      (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hρ (by linarith))).le)

include hev hV hP_ran hP_id hP_sym hρ hγ hCB hCJ hV_mem hBern hJack hs0 hsγ in
private lemma spectralNormSq_proj_le_sum_detail (N : ℕ) (u : H) :
    let r := ρ ^ (-(γ - s))
    let C_scs := max (C_B ^ (2 * s / γ)) (C_B * (C_J * ρ ^ γ) ^ ((γ - s) / γ) * C_B ^ (s / γ))
    b.spectralNormSq ev s (P N u) ≤ C_scs * ((1 + r) / (1 - r)) *
      ∑ k ∈ Finset.range (N + 1), ρ ^ (2 * (k : ℝ) * s) * ‖multiscaleDetail P k u‖ ^ 2 := by
  intro r C_scs
  have hρ0 : 0 < ρ := by linarith
  rw [← sum_multiscaleDetail P N u, b.spectralNormSq_sum hev s (Finset.range (N + 1))
    (fun k ↦ multiscaleDetail P k u) fun k _ ↦
      (bernstein_interp hev hρ hγ hCB hV_mem hBern hs0.le hsγ.le k
        (multiscaleDetail_mem hV hP_ran k u)).1]
  have hpair (k : ℕ) (_ : k ∈ Finset.range (N + 1)) (j : ℕ) (_ : j ∈ Finset.range (N + 1)) :
      b.spectralInner ev s (multiscaleDetail P k u) (multiscaleDetail P j u) ≤
        C_scs * r ^ Nat.dist k j * (ρ ^ ((k : ℝ) * s) * ‖multiscaleDetail P k u‖) *
          (ρ ^ ((j : ℝ) * s) * ‖multiscaleDetail P j u‖) := by
    wlog hkj : k ≤ j generalizing k j
    · rw [b.spectralInner_comm, Nat.dist_comm]
      exact (this j (by assumption) k (by assumption) (le_of_not_ge hkj)).trans_eq (by ring)
    rw [show r ^ Nat.dist k j = ρ ^ (((k : ℝ) - j) * (γ - s)) by
      dsimp [r]; rw [rpow_nat_pow_eq hρ0.le, Nat.dist_eq_sub_of_le hkj, Nat.cast_sub hkj]
      congr 1; ring]
    exact (le_abs_self _).trans <|
      strengthenedCauchySchwarz_detail hev hP_ran hρ hγ hCB hCJ hV_mem hBern hJack hs0 hsγ hkj
        (multiscaleDetail_mem hV hP_ran k u) (multiscaleDetail_mem hV hP_ran j u)
        (fun hj _ hw ↦ inner_multiscaleDetail_succ_orth hV hP_id hP_sym hj u hw)
  refine (sum_bilin_geometric_decay_le (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hρ (by linarith))
    ((Real.rpow_nonneg hCB _).trans (le_max_left _ _)) (Finset.range (N + 1))
    (a := fun k ↦ ρ ^ ((k : ℝ) * s) * ‖multiscaleDetail P k u‖)
    (fun _ ↦ by positivity) hpair).trans_eq ?_
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [mul_pow, rpow_sq_eq hρ0.le]; congr 2; ring)

include hc hge hV hP_ran hP_id hP_sym hρ hJack hs0 hsγ in
private lemma tsum_detail_le_spectralNormSq {u : H} (hu : b.InSpectralSpace ev s u) :
    let K_low := c ^ (-s) + 2 * max 1 (C_J ^ 2) * ρ ^ (2 * s) *
      (ρ ^ (2 * s) / (ρ ^ (2 * s) - 1) + 1 / (1 - ρ ^ (-2 * (γ - s))))
    Summable (fun k : ℕ ↦ ρ ^ (2 * (k : ℝ) * s) * ‖multiscaleDetail P k u‖ ^ 2) ∧
      ∑' k : ℕ, ρ ^ (2 * (k : ℝ) * s) * ‖multiscaleDetail P k u‖ ^ 2 ≤
        K_low * b.spectralNormSq ev s u := by
  intro K_low
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨htail_s, htail_le⟩ := tsum_tail_proj_le_spectralNormSq (fun i ↦ hc.trans_le (hge i))
    hP_ran hP_id hP_sym hρ hJack hs0 hsγ hu
  have hsucc := Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (rpow_succ_detail_le hV hP_ran hP_id hP_sym hρ u) (htail_s.mul_left (ρ ^ (2 * s)))
  have hsumm := (summable_nat_add_iff (f := fun k : ℕ ↦
    ρ ^ (2 * (k : ℝ) * s) * ‖multiscaleDetail P k u‖ ^ 2) 1).1 hsucc
  refine ⟨hsumm, ?_⟩
  rw [← hsumm.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.rpow_zero, one_mul,
    multiscaleDetail_zero_apply]
  have h0 := norm_sq_proj_zero_le hc hge hP_ran hP_id hP_sym hs0.le hu
  have htail := ((hsucc.tsum_le_tsum (rpow_succ_detail_le hV hP_ran hP_id hP_sym hρ u)
    (htail_s.mul_left (ρ ^ (2 * s)))).trans_eq tsum_mul_left).trans
    (mul_le_mul_of_nonneg_left htail_le (by positivity))
  dsimp [K_low]; linarith

include hc hge hV hP_ran hP_id hP_sym hρ hγ hCB hCJ hV_mem hBern hJack hs0 hsγ in
/-- Finite-level Dahmen–Stevenson / Oswald multiscale norm equivalence for `0 < s < γ` on `V N`. -/
theorem multiscaleNormEquiv_finset (N : ℕ) {u : H} (hu : u ∈ V N) :
    let r := ρ ^ (-(γ - s))
    let C_scs := max (C_B ^ (2 * s / γ)) (C_B * (C_J * ρ ^ γ) ^ ((γ - s) / γ) * C_B ^ (s / γ))
    let c₂ := C_scs * ((1 + r) / (1 - r))
    let K_low := c ^ (-s) + 2 * max 1 (C_J ^ 2) * ρ ^ (2 * s) *
      (ρ ^ (2 * s) / (ρ ^ (2 * s) - 1) + 1 / (1 - ρ ^ (-2 * (γ - s))))
    (1 / K_low) * ∑ k ∈ Finset.range (N + 1), ρ ^ (2 * (k : ℝ) * s) * ‖multiscaleDetail P k u‖ ^ 2 ≤
        b.spectralNormSq ev s u ∧
      b.spectralNormSq ev s u ≤
        c₂ * ∑ k ∈ Finset.range (N + 1), ρ ^ (2 * (k : ℝ) * s) * ‖multiscaleDetail P k u‖ ^ 2 := by
  intro r C_scs c₂ K_low
  have hev' : ∀ i, 0 < ev i := fun i ↦ hc.trans_le (hge i)
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨hsumm, hle⟩ := tsum_detail_le_spectralNormSq hc hge hV hP_ran hP_id hP_sym hρ hJack
    hs0 hsγ (bernstein_interp hev' hρ hγ hCB hV_mem hBern hs0.le hsγ.le N hu).1
  refine ⟨by rw [one_div, inv_mul_le_iff₀ (k_pos_of_dyad hc hρ hs0 hsγ (by positivity))]
             exact (hsumm.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ by positivity).trans hle, ?_⟩
  simpa only [hP_id N u hu] using spectralNormSq_proj_le_sum_detail hev' hV hP_ran hP_id hP_sym hρ
    hγ hCB hCJ hV_mem hBern hJack hs0 hsγ N u

include hc hge hV hP_ran hP_id hP_sym hρ hγ hCB hCJ hV_mem hBern hJack hs0 hsγ in
/-- Infinite-level Dahmen–Stevenson / Oswald multiscale characterization and norm equivalence for
`0 < s < γ`. -/
theorem multiscaleNormEquiv_pos {u : H} (htend : Tendsto (fun N ↦ P N u) atTop (𝓝 u)) :
    let r := ρ ^ (-(γ - s))
    let C_scs := max (C_B ^ (2 * s / γ)) (C_B * (C_J * ρ ^ γ) ^ ((γ - s) / γ) * C_B ^ (s / γ))
    let c₂ := C_scs * ((1 + r) / (1 - r))
    let K_low := c ^ (-s) + 2 * max 1 (C_J ^ 2) * ρ ^ (2 * s) *
      (ρ ^ (2 * s) / (ρ ^ (2 * s) - 1) + 1 / (1 - ρ ^ (-2 * (γ - s))))
    (b.InSpectralSpace ev s u ↔
        Summable (fun k : ℕ ↦ ρ ^ (2 * (k : ℝ) * s) * ‖multiscaleDetail P k u‖ ^ 2)) ∧
      (b.InSpectralSpace ev s u →
        (1 / K_low) * ∑' k : ℕ, ρ ^ (2 * (k : ℝ) * s) * ‖multiscaleDetail P k u‖ ^ 2 ≤
          b.spectralNormSq ev s u ∧
        b.spectralNormSq ev s u ≤
          c₂ * ∑' k : ℕ, ρ ^ (2 * (k : ℝ) * s) * ‖multiscaleDetail P k u‖ ^ 2) := by
  intro r C_scs c₂ K_low
  have hev' : ∀ i, 0 < ev i := fun i ↦ hc.trans_le (hge i)
  have hρ0 : 0 < ρ := by linarith
  have hc₂ : 0 ≤ c₂ := c2_nonneg hρ hCB hsγ
  have hupper (hsumm : Summable fun k : ℕ ↦ ρ ^ (2 * (k : ℝ) * s) * ‖multiscaleDetail P k u‖ ^ 2) :
      b.InSpectralSpace ev s u ∧ b.spectralNormSq ev s u ≤
        c₂ * ∑' k : ℕ, ρ ^ (2 * (k : ℝ) * s) * ‖multiscaleDetail P k u‖ ^ 2 := by
    have hF (F : Finset ι) : ∑ i ∈ F, (ev i) ^ s * (b.repr u i) ^ 2 ≤
        c₂ * ∑' k : ℕ, ρ ^ (2 * (k : ℝ) * s) * ‖multiscaleDetail P k u‖ ^ 2 := by
      have ht_F : Tendsto (fun N ↦ ∑ i ∈ F, (ev i) ^ s * (b.repr (P N u) i) ^ 2) atTop
          (𝓝 (∑ i ∈ F, (ev i) ^ s * (b.repr u i) ^ 2)) := by
        classical
        induction F using Finset.induction_on with
        | empty => simp
        | insert a _ ha ih =>
          simp only [Finset.sum_insert ha]
          exact (tendsto_const_nhds.mul ((((lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 2 a).continuous.comp
            b.repr.continuous).tendsto u).comp htend |>.pow 2)).add ih
      refine le_of_tendsto ht_F (Eventually.of_forall fun N ↦ ?_)
      have hPN := (bernstein_interp hev' hρ hγ hCB hV_mem hBern hs0.le hsγ.le N (hP_ran N u)).1
      exact (((b.inSpectralSpace_iff ev s (P N u)).1 hPN).sum_le_tsum F fun i _ ↦
        mul_nonneg (Real.rpow_nonneg (hev' i).le _) (sq_nonneg _)).trans <|
        (b.spectralNormSq_def ev s (P N u)).symm.trans_le <|
        (spectralNormSq_proj_le_sum_detail hev' hV hP_ran hP_id hP_sym hρ hγ hCB hCJ hV_mem
          hBern hJack hs0 hsγ N u).trans <| mul_le_mul_of_nonneg_left
            (hsumm.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ by positivity) hc₂
    have hu_s := (b.inSpectralSpace_iff ev s u).2 <|
      summable_of_sum_le (fun i ↦ mul_nonneg (Real.rpow_nonneg (hev' i).le _) (sq_nonneg _)) hF
    exact ⟨hu_s, (b.spectralNormSq_def ev s u).trans_le <|
      ((b.inSpectralSpace_iff ev s u).1 hu_s).tsum_le_of_sum_le hF⟩
  refine ⟨⟨fun hu ↦ (tsum_detail_le_spectralNormSq hc hge hV hP_ran hP_id hP_sym hρ hJack
      hs0 hsγ hu).1, fun hsumm ↦ (hupper hsumm).1⟩, fun hu ↦ ?_⟩
  obtain ⟨hsumm, hlow⟩ := tsum_detail_le_spectralNormSq hc hge hV hP_ran hP_id hP_sym hρ hJack
    hs0 hsγ hu
  exact ⟨by rw [one_div, inv_mul_le_iff₀ (k_pos_of_dyad hc hρ hs0 hsγ (by positivity))]; exact hlow,
    (hupper hsumm).2⟩

include hc hge hV hP_ran hP_id hP_sym hρ hγ hCB hCJ hV_mem hBern hJack hs0 hsγ in
/-- Tail-projection characterization and norm equivalence for `0 < s < γ`. -/
theorem tailProjNormEquiv_pos {u : H} (htend : Tendsto (fun N ↦ P N u) atTop (𝓝 u)) :
    let r := ρ ^ (-(γ - s))
    let C_scs := max (C_B ^ (2 * s / γ)) (C_B * (C_J * ρ ^ γ) ^ ((γ - s) / γ) * C_B ^ (s / γ))
    let c₂ := C_scs * ((1 + r) / (1 - r))
    let K_tail := c ^ (-s) + 2 * max 1 (C_J ^ 2) *
      (ρ ^ (2 * s) / (ρ ^ (2 * s) - 1) + 1 / (1 - ρ ^ (-2 * (γ - s))))
    (b.InSpectralSpace ev s u ↔
        Summable (fun k : ℕ ↦ ρ ^ (2 * (k : ℝ) * s) * ‖u - P k u‖ ^ 2)) ∧
      (b.InSpectralSpace ev s u →
        (1 / K_tail) * (‖P 0 u‖ ^ 2 + ∑' k : ℕ, ρ ^ (2 * (k : ℝ) * s) * ‖u - P k u‖ ^ 2) ≤
          b.spectralNormSq ev s u ∧
        b.spectralNormSq ev s u ≤
          c₂ * ρ ^ (2 * s) *
            (‖P 0 u‖ ^ 2 + ∑' k : ℕ, ρ ^ (2 * (k : ℝ) * s) * ‖u - P k u‖ ^ 2)) := by
  intro r C_scs c₂ K_tail
  have hev' : ∀ i, 0 < ev i := fun i ↦ hc.trans_le (hge i)
  have hme := multiscaleNormEquiv_pos hc hge hV hP_ran hP_id hP_sym hρ hγ hCB hCJ hV_mem hBern
    hJack hs0 hsγ htend
  refine ⟨⟨fun hu ↦
      (tsum_tail_proj_le_spectralNormSq hev' hP_ran hP_id hP_sym hρ hJack hs0 hsγ hu).1,
    fun hts ↦ hme.1.2 <| (summable_nat_add_iff (f := fun k : ℕ ↦
        ρ ^ (2 * (k : ℝ) * s) * ‖multiscaleDetail P k u‖ ^ 2) 1).1 <|
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (rpow_succ_detail_le hV hP_ran hP_id hP_sym hρ u)
        (hts.mul_left (ρ ^ (2 * s)))⟩, fun hu ↦ ?_⟩
  obtain ⟨htail_s, htail_le⟩ :=
    tsum_tail_proj_le_spectralNormSq hev' hP_ran hP_id hP_sym hρ hJack hs0 hsγ hu
  have hK : 0 < K_tail := by
    simpa only [mul_one] using k_pos_of_dyad (C_J := C_J) hc hρ hs0 hsγ one_pos
  have h0_le := norm_sq_proj_zero_le hc hge hP_ran hP_id hP_sym hs0.le hu
  refine ⟨by rw [one_div, inv_mul_le_iff₀ hK]; dsimp [K_tail]; linarith, ?_⟩
  have hds := hme.1.1 hu
  have hsplit : ∑' k : ℕ, ρ ^ (2 * (k : ℝ) * s) * ‖multiscaleDetail P k u‖ ^ 2 ≤
      ρ ^ (2 * s) * (‖P 0 u‖ ^ 2 + ∑' j : ℕ, ρ ^ (2 * (j : ℝ) * s) * ‖u - P j u‖ ^ 2) := by
    rw [← hds.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.rpow_zero, one_mul,
      multiscaleDetail_zero_apply]
    have hts : ∑' j : ℕ, ρ ^ (2 * ((j + 1 : ℕ) : ℝ) * s) * ‖multiscaleDetail P (j + 1) u‖ ^ 2 ≤
        ρ ^ (2 * s) * ∑' j : ℕ, ρ ^ (2 * (j : ℝ) * s) * ‖u - P j u‖ ^ 2 := by
      rw [← tsum_mul_left]
      exact ((summable_nat_add_iff 1).2 hds).tsum_le_tsum
        (rpow_succ_detail_le hV hP_ran hP_id hP_sym hρ u) (htail_s.mul_left (ρ ^ (2 * s)))
    linarith [le_mul_of_one_le_left (sq_nonneg ‖P 0 u‖)
      (Real.one_le_rpow hρ.le (by linarith : 0 ≤ 2 * s))]
  rw [mul_assoc]; exact (hme.2 hu).2.trans (mul_le_mul_of_nonneg_left hsplit (c2_nonneg hρ hCB hsγ))

end ScaleAndProjections

/-! ### 5. Nontrivial Multiscale Witness on `ℓ²(ℕ, ℝ)` -/

/-- Non-vacuity and non-tautology witness on `ℓ²(ℕ, ℝ)` with dyadic spectrum `ev n = 2^(2n)`. -/
theorem witness_multiscale_l2 :
    let b : HilbertBasis ℕ ℝ (ℓ^2(ℕ, ℝ)) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
    let ev : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (2 * n)
    ∃ (V : ℕ → Submodule ℝ (ℓ^2(ℕ, ℝ))) (P : ℕ → ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)),
      Monotone V ∧ (∀ k x, P k x ∈ V k) ∧ (∀ k, ∀ v ∈ V k, P k v = v) ∧
      (∀ k x y, ⟪P k x, y⟫_ℝ = ⟪x, P k y⟫_ℝ) ∧ (∀ u, Tendsto (fun N ↦ P N u) atTop (𝓝 u)) ∧
      (∀ k, ∀ v ∈ V k, b.InSpectralSpace ev 1 v) ∧
      (∀ k, ∀ v ∈ V k, b.spectralNorm ev 1 v ≤ 1 * (2 : ℝ) ^ ((k : ℝ) * 1) * ‖v‖) ∧
      (∀ k, ∀ v, b.InSpectralSpace ev 1 v →
        ‖v - P k v‖ ≤ 1 * (2 : ℝ) ^ (-(k : ℝ) * 1) * b.spectralNorm ev 1 v) ∧
      (∃ u : ℓ^2(ℕ, ℝ), u ≠ 0 ∧ b.InSpectralSpace ev (1 / 2) u ∧
        b.spectralNormSq ev (1 / 2) u = 3) ∧
      (∃ w : ℓ^2(ℕ, ℝ), ¬ b.InSpectralSpace ev (1 / 2) w) := by
  intro b ev
  have hnorm_lp (x : ℓ^2(ℕ, ℝ)) : ‖x‖ ^ 2 = ∑' n : ℕ, (x n) ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  let V : ℕ → Submodule ℝ (ℓ^2(ℕ, ℝ)) := fun k ↦
    { carrier := {x | ∀ n, k < n → x n = 0}, zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy n hn ↦ by simp [hx n hn, hy n hn]
      smul_mem' := fun _ _ hx n hn ↦ by simp [hx n hn] }
  let χ : ℕ → ℕ → ℝ := fun k n ↦ if n ≤ k then 1 else 0
  have hχ_bd (k : ℕ) : ∃ C, ∀ n, |χ k n| ≤ C := ⟨1, fun n ↦ by dsimp [χ]; split_ifs <;> norm_num⟩
  let P : ℕ → ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := fun k ↦ b.spectralMultiplier (χ k) (hχ_bd k)
  have hP (k : ℕ) (x : ℓ^2(ℕ, ℝ)) (n : ℕ) : P k x n = if n ≤ k then x n else 0 := by
    change b.repr (b.spectralMultiplier (χ k) (hχ_bd k) x) n = _
    rw [b.repr_spectralMultiplier]; dsimp [χ]; split_ifs <;> simp [b]
  have htend (u : ℓ^2(ℕ, ℝ)) : Tendsto (fun N ↦ P N u) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsu : Summable fun n : ℕ ↦ (u n) ^ 2 := b.summable_repr_sq u
    have hsq_eq (N : ℕ) : ‖P N u - u‖ ^ 2 =
        (∑' n : ℕ, (u n) ^ 2) - ∑ n ∈ Finset.range (N + 1), (u n) ^ 2 := by
      have hsd : Summable fun n : ℕ ↦ ((P N u - u) n) ^ 2 := b.summable_repr_sq (P N u - u)
      rw [hnorm_lp, ← hsd.sum_add_tsum_nat_add (N + 1), Finset.sum_eq_zero fun n hn ↦ by
          change (P N u n - u n) ^ 2 = 0
          rw [hP]; simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)],
        zero_add, ← hsu.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]
      exact tsum_congr fun n ↦ by
        change (P N u (n + (N + 1)) - u (n + (N + 1))) ^ 2 = _
        rw [hP]; simp [show ¬ n + (N + 1) ≤ N by omega]
    have hsq0 : Tendsto (fun N : ℕ ↦ ‖P N u - u‖ ^ 2) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds.sub
        (hsu.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).congr fun N ↦ (hsq_eq N).symm
    simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq0).congr fun N ↦
      Real.sqrt_sq (norm_nonneg _)
  have hV_mem (k : ℕ) (v : ℓ^2(ℕ, ℝ)) (hv : v ∈ V k) : b.InSpectralSpace ev 1 v :=
    (b.inSpectralSpace_iff ev 1 v).2 <|
      summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun n hn ↦ by
        change (ev n) ^ (1 : ℝ) * (v n) ^ 2 = 0
        rw [hv n (by simp only [Finset.mem_range, not_lt] at hn; omega)]; ring
  refine ⟨V, P, fun _ _ hkj _ hx n hn ↦ hx n (lt_of_le_of_lt hkj hn),
    fun k x n hn ↦ by rw [hP]; simp [not_le.2 hn],
    fun k v hv ↦ lp.ext <| funext fun n ↦ by
      rw [hP]; split_ifs with h; · rfl
      · exact (hv n (not_le.1 h)).symm,
    fun k x y ↦ b.isSymmetric_spectralMultiplier (χ k) (hχ_bd k) x y, htend, hV_mem, ?_, ?_, ?_, ?_⟩
  · intro k v hv; refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [b.spectralNorm_sq (fun _ ↦ by positivity), b.spectralNormSq_def, one_mul, mul_pow,
      rpow_sq_eq zero_le_two, hnorm_lp, ← tsum_mul_left]
    refine ((b.inSpectralSpace_iff ev 1 v).1 (hV_mem k v hv)).tsum_le_tsum (fun n ↦ ?_)
      ((b.summable_repr_sq v).mul_left _)
    change (ev n) ^ (1 : ℝ) * (v n) ^ 2 ≤ _
    by_cases hnk : n ≤ k
    · rw [Real.rpow_one]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      dsimp [ev]; rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith [show (n : ℝ) ≤ k by exact_mod_cast hnk])
    · rw [hv n (not_le.1 hnk)]; simp
  · intro k v hv; refine le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (by positivity) (b.spectralNorm_nonneg _ _ _)) ?_
    rw [one_mul, mul_pow, rpow_sq_eq zero_le_two, b.spectralNorm_sq (fun _ ↦ by positivity),
      b.spectralNormSq_def, ← tsum_mul_left, hnorm_lp]
    refine (b.summable_repr_sq (v - P k v)).tsum_le_tsum (fun n ↦ ?_)
      (((b.inSpectralSpace_iff ev 1 v).1 hv).mul_left _)
    change (v n - P k v n) ^ 2 ≤ _; rw [hP, Real.rpow_one]
    split_ifs with hnk
    · rw [sub_self, zero_pow two_ne_zero]; positivity
    · rw [sub_zero, ← mul_assoc]; refine le_mul_of_one_le_left (sq_nonneg _) ?_
      have hlt : (k : ℝ) < n := by exact_mod_cast not_le.1 hnk
      dsimp [ev]; rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
      exact Real.one_le_rpow one_le_two (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
  · let u : ℓ^2(ℕ, ℝ) := lp.single 2 0 1 + lp.single 2 1 1
    have hu (n : ℕ) : u n = (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) := by
      simp [u, lp.single_apply, Pi.single_apply]
    have h0 : ∀ n ∉ ({0, 1} : Finset ℕ), (ev n) ^ (1 / 2 : ℝ) * (b.repr u n) ^ 2 = 0 := by
      intro n hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      change (ev n) ^ (1 / 2 : ℝ) * (u n) ^ 2 = 0; simp [hu, hn.1, hn.2]
    refine ⟨u, fun h ↦ by have := congr_arg (fun z : ℓ^2(ℕ, ℝ) ↦ z 0) h; simp [hu] at this,
      (b.inSpectralSpace_iff ev (1 / 2) u).2 (summable_of_ne_finset_zero h0), ?_⟩
    rw [b.spectralNormSq_def, tsum_eq_sum h0, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    change (ev 0) ^ (1 / 2 : ℝ) * (u 0) ^ 2 + (ev 1) ^ (1 / 2 : ℝ) * (u 1) ^ 2 = 3
    simp only [hu, ev]; norm_num
  · have hsw : Summable fun n : ℕ ↦ ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).congr fun n ↦ by
        rw [rpow_sq_eq zero_le_two, inv_pow, ← Real.rpow_natCast (2 : ℝ) n,
          ← Real.rpow_neg zero_le_two]; congr 1; ring
    let w : ℓ^2(ℕ, ℝ) := ⟨fun n ↦ (2 : ℝ) ^ (-(n : ℝ) / 2),
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2 <| by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hsw⟩
    refine ⟨w, fun hw ↦ ?_⟩; rw [b.inSpectralSpace_iff] at hw
    have hconst : (fun n : ℕ ↦ (ev n) ^ (1 / 2 : ℝ) * (b.repr w n) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext n; change ((2 : ℝ) ^ (2 * n)) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = 1
      rw [← Real.rpow_natCast (2 : ℝ) (2 * n), ← Real.rpow_mul zero_le_two, rpow_sq_eq zero_le_two,
        ← Real.rpow_add two_pos,
        show ((2 * n : ℕ) : ℝ) * (1 / 2) + 2 * (-(n : ℝ) / 2) = 0 by push_cast; ring,
        Real.rpow_zero]
    rw [hconst] at hw
    have h0 := hw.tendsto_cofinite_zero; rw [Nat.cofinite_eq_atTop] at h0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

end MultiscaleNormEquivalence

end
