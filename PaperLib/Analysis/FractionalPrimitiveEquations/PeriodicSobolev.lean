module

public import PaperLib.Analysis.FractionalPrimitiveEquations.HarmonicBounds

import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Hardy–Littlewood–Sobolev Critical 1D Periodic Fractional Sobolev Embedding

Pure-proof under standard Lean axioms of the critical one-dimensional periodic fractional Sobolev
embedding on
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`) with normalized Haar probability measure:
for every $q \ge 2$ and every zero-mean profile
$f \in L^2(\mathbb{T}) \cap \mathcal{D}(\Lambda_h^{1/2 - 1/q})$, one has $f \in L^q(\mathbb{T})$
with
$$
  \|f\|_{L^q(\mathbb{T})} \le C_q \|\Lambda_h^{1/2 - 1/q} f\|_{L^2(\mathbb{T})}.
$$
The case $q = 2$ follows from Parseval's identity (`periodicFractionalSobolevEmbeddingAt_univ_two`).
For $q > 2$, we set $s = 1/2 - 1/q \in (0, 1/2)$, express the symmetric Fourier partial sums
$S_N f$ as periodic convolutions against the truncated periodic Riesz kernel $K_{s, N}$, prove the
uniform bound $|K_{s, N}(t)| \le C_s |t|^{s - 1}$ on $[-1/2, 1/2] \setminus \{0\}$ via the mean
value theorem and Abel summation by parts, dominate $|S_N f|$ by the Euclidean Riesz potential
`TauCeti.rieszPotential`, invoke `TauCeti.exists_eLpNorm_rieszPotential_le`, and pass to the limit
$N \to \infty$ using $L^2$-convergence of Fourier series and `eLpNorm_le_of_tendstoInMeasure`.

## Main declarations

- `hardyLittlewood_periodicFractionalSobolevEmbeddingAt`: critical periodic fractional Sobolev
  embedding at any fixed exponent $q \ge 2$ on `Set.univ`.
- `hardyLittlewood_periodicFractionalSobolevEmbedding`: critical periodic fractional Sobolev
  embedding on any profile class $\mathcal{F}$.
- `hardyLittlewoodPeriodicSobolevStatement`: unconditional proof under standard Lean axioms of
  `HardyLittlewoodPeriodicSobolevStatement`.
- `exists_lpNorm_circleFracLaplacian_sobolev_bound`: nonzero-order critical periodic fractional
  Sobolev bound $\|\Lambda_h^s g\|_{L^q(\mathbb{T})} \le C \|\Lambda_h^{s + 1/2 - 1/q} g\|_{L^2}$
  for $s > 0$ and $q \ge 2$ without a zero-mean hypothesis.
- `memLp_of_memCircleMultiplierDomain_sobolev`: $L^q(\mathbb{T})$ membership corollary for
  zero-mean profiles in $L^2(\mathbb{T}) \cap \mathcal{D}(\Lambda_h^{1/2 - 1/q})$.
-/

@[expose] public section

section PeriodicSobolev

namespace FractionalPrimitiveEquations

open MeasureTheory AddCircle Filter Set
open scoped ENNReal NNReal ComplexConjugate Topology

/-! ### Truncated Periodic Riesz Kernel and Uniform Pointwise Decay -/

private noncomputable def rieszCosSum (s : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ^ (-s) *
    Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t)

private noncomputable def rieszKernelTrunc (s : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range N,
    (2 * Real.pi * ((j + 1 : ℕ) : ℝ)) ^ (-s) *
      Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t)

private noncomputable def circleRieszKernelTrunc (s : ℝ) (N : ℕ) (u : UnitAddCircle) : ℝ :=
  2 * ∑ j ∈ Finset.range N,
    (2 * Real.pi * ((j + 1 : ℕ) : ℝ)) ^ (-s) * cosMode ((j + 1 : ℕ) : ℤ) u

private lemma rieszKernelTrunc_eq_factor_mul_rieszCosSum (s : ℝ) (N : ℕ) (t : ℝ) :
    rieszKernelTrunc s N t = 2 * (2 * Real.pi) ^ (-s) * rieszCosSum s N t := by
  simp only [rieszKernelTrunc, rieszCosSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  ring

private lemma circleRieszKernelTrunc_coe (s : ℝ) (N : ℕ) (t : ℝ) :
    circleRieszKernelTrunc s N (t : UnitAddCircle) = rieszKernelTrunc s N t := by
  simp only [circleRieszKernelTrunc, rieszKernelTrunc]
  refine congr_arg (2 * ·) (Finset.sum_congr rfl fun j _ ↦ congr_arg _ ?_)
  rw [cosMode_apply, fourier_coe_apply]
  have hexp : (2 : ℂ) * Real.pi * Complex.I * (((j + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ) / (1 : ℝ) =
      ((2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]

private lemma rieszCosSum_neg (s : ℝ) (N : ℕ) (t : ℝ) :
    rieszCosSum s N (-t) = rieszCosSum s N t := by
  simp only [rieszCosSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_neg, Real.cos_neg]

private lemma rpow_neg_le_diff_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) ^ (-s) ≤
      (((j + 1 : ℕ) : ℝ) ^ (1 - s) - (j : ℝ) ^ (1 - s)) / (1 - s) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hab : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (1 - s)) (Icc (j : ℝ) ((j + 1 : ℕ) : ℝ)) :=
    (Real.continuous_rpow_const h1s.le).continuousOn
  have hderiv : ∀ c ∈ Ioo (j : ℝ) ((j + 1 : ℕ) : ℝ),
      HasDerivAt (fun u : ℝ ↦ u ^ (1 - s)) ((1 - s) * c ^ (-s)) c := fun c hc ↦ by
    have hcpos : 0 < c := (Nat.cast_nonneg j).trans_lt hc.1
    simpa [sub_sub_cancel_left] using
      (Real.hasDerivAt_rpow_const (x := c) (p := 1 - s) (Or.inl hcpos.ne'))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (1 - s))
    (fun u ↦ (1 - s) * u ^ (-s)) hab hcont hderiv
  have hden : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
  rw [hden, div_one] at hslope
  have hcpos : 0 < c := (Nat.cast_nonneg j).trans_lt hc.1
  have hle : ((j + 1 : ℕ) : ℝ) ^ (-s) ≤ c ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hcpos hc.2.le (neg_nonpos.mpr hs0.le)
  rw [le_div_iff₀ h1s, mul_comm, ← hslope]
  exact mul_le_mul_of_nonneg_left hle h1s.le

private lemma sum_rpow_neg_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (L : ℕ) :
    ∑ j ∈ Finset.range L, ((j + 1 : ℕ) : ℝ) ^ (-s) ≤ (L : ℝ) ^ (1 - s) / (1 - s) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  calc ∑ j ∈ Finset.range L, ((j + 1 : ℕ) : ℝ) ^ (-s)
      ≤ ∑ j ∈ Finset.range L, (((j + 1 : ℕ) : ℝ) ^ (1 - s) - (j : ℝ) ^ (1 - s)) / (1 - s) :=
        Finset.sum_le_sum fun j _ ↦ rpow_neg_le_diff_rpow hs0 hs1 j
    _ = (∑ j ∈ Finset.range L, (((j + 1 : ℕ) : ℝ) ^ (1 - s) - (j : ℝ) ^ (1 - s))) / (1 - s) := by
        rw [Finset.sum_div]
    _ = ((L : ℝ) ^ (1 - s) - (0 : ℝ) ^ (1 - s)) / (1 - s) := by
        rw [Finset.sum_range_sub (fun n : ℕ ↦ (n : ℝ) ^ (1 - s)) L]; simp
    _ = (L : ℝ) ^ (1 - s) / (1 - s) := by rw [Real.zero_rpow h1s.ne', sub_zero]

private lemma two_sin_mul_sum_cos (m : ℕ) (α : ℝ) :
    2 * Real.sin α * ∑ j ∈ Finset.range m, Real.cos (((j + 1 : ℕ) : ℝ) * (2 * α)) =
      Real.sin (((2 * m + 1 : ℕ) : ℝ) * α) - Real.sin α := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 := Real.sin_add (((2 * m + 2 : ℕ) : ℝ) * α) α
    have h2 := Real.sin_sub (((2 * m + 2 : ℕ) : ℝ) * α) α
    rw [show ((2 * m + 2 : ℕ) : ℝ) * α + α = ((2 * (m + 1) + 1 : ℕ) : ℝ) * α by push_cast; ring]
      at h1
    rw [show ((2 * m + 2 : ℕ) : ℝ) * α - α = ((2 * m + 1 : ℕ) : ℝ) * α by push_cast; ring] at h2
    rw [show ((m + 1 : ℕ) : ℝ) * (2 * α) = ((2 * m + 2 : ℕ) : ℝ) * α by push_cast; ring]
    linarith

private lemma abel_sum_identity (a D : ℕ → ℝ) (M K : ℕ) :
    (∑ j ∈ Finset.Ico M (M + K), a j * (D (j + 1) - D j)) =
      a (M + K) * D (M + K) - a M * D M +
        ∑ j ∈ Finset.Ico M (M + K), (a j - a (j + 1)) * D (j + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right M K),
      Finset.sum_Ico_succ_top (Nat.le_add_right M K), ih]
    ring

private lemma sum_Ico_sub_succ (a : ℕ → ℝ) (M K : ℕ) :
    (∑ j ∈ Finset.Ico M (M + K), (a j - a (j + 1))) = a M - a (M + K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right M K), ih]
    ring

private lemma abs_rieszCosSum_le_of_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (N : ℕ) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    |rieszCosSum s N t| ≤ (2 ^ (s - 1) / (1 - s) + 2 ^ s) * t ^ (s - 1) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  let M : ℕ := ⌊(2 * t)⁻¹⌋₊
  have hM_le : (M : ℝ) ≤ (2 * t)⁻¹ := Nat.floor_le (by positivity)
  have hM_gt : (2 * t)⁻¹ < ((M + 1 : ℕ) : ℝ) := by
    simpa [M] using Nat.lt_floor_add_one (2 * t)⁻¹
  have hhead (L : ℕ) (hLM : L ≤ M) :
      |∑ j ∈ Finset.range L, ((j + 1 : ℕ) : ℝ) ^ (-s) *
        Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t)| ≤
      (2 ^ (s - 1) / (1 - s)) * t ^ (s - 1) := by
    calc |∑ j ∈ Finset.range L, ((j + 1 : ℕ) : ℝ) ^ (-s) *
            Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t)|
        ≤ ∑ j ∈ Finset.range L, |((j + 1 : ℕ) : ℝ) ^ (-s) *
            Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range L, ((j + 1 : ℕ) : ℝ) ^ (-s) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      _ ≤ (L : ℝ) ^ (1 - s) / (1 - s) := sum_rpow_neg_le hs0 hs1 L
      _ ≤ ((2 * t)⁻¹) ^ (1 - s) / (1 - s) := by
          gcongr
          exact (Nat.cast_le.mpr hLM).trans hM_le
      _ = (2 ^ (s - 1) / (1 - s)) * t ^ (s - 1) := by
          rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
            show -(1 - s) = s - 1 by ring, Real.mul_rpow zero_le_two ht0.le, mul_div_right_comm]
  by_cases hNM : N ≤ M
  · calc |rieszCosSum s N t|
        ≤ (2 ^ (s - 1) / (1 - s)) * t ^ (s - 1) := hhead N hNM
      _ ≤ (2 ^ (s - 1) / (1 - s) + 2 ^ s) * t ^ (s - 1) := by
          gcongr; exact le_add_of_nonneg_right (by positivity)
  · push Not at hNM
    let a : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) ^ (-s)
    let D : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t)
    have hsin_ge : 2 * t ≤ Real.sin (Real.pi * t) := by
      have hbd := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith [Real.pi_pos])
      calc 2 * t = 2 / Real.pi * (Real.pi * t) := by field_simp [Real.pi_pos.ne']
        _ ≤ Real.sin (Real.pi * t) := hbd
    have hsin_pos : 0 < Real.sin (Real.pi * t) := (by positivity : 0 < 2 * t).trans_le hsin_ge
    have hD_bd (m : ℕ) : |D m| ≤ (2 * t)⁻¹ := by
      have hid := two_sin_mul_sum_cos m (Real.pi * t)
      have harg (j : ℕ) : ((j + 1 : ℕ) : ℝ) * (2 * (Real.pi * t)) =
          2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t := by ring
      simp_rw [harg] at hid
      have hsin1 := Real.abs_sin_le_one (((2 * m + 1 : ℕ) : ℝ) * (Real.pi * t))
      have hsin2 := Real.abs_sin_le_one (Real.pi * t)
      have hsin_diff : |Real.sin (((2 * m + 1 : ℕ) : ℝ) * (Real.pi * t)) -
          Real.sin (Real.pi * t)| ≤ 2 := (abs_sub _ _).trans (by linarith)
      have hmul : 2 * (2 * t) * |D m| ≤ 2 := by
        calc 2 * (2 * t) * |D m|
            ≤ 2 * Real.sin (Real.pi * t) * |D m| := by gcongr
          _ = |2 * Real.sin (Real.pi * t) * D m| := by
              rw [abs_mul, abs_of_pos (mul_pos two_pos hsin_pos)]
          _ ≤ 2 := hid ▸ hsin_diff
      have h2t_pos : 0 < 2 * t := by positivity
      calc |D m| = |D m| * (2 * t) * (2 * t)⁻¹ := (mul_inv_cancel_right₀ h2t_pos.ne' _).symm
        _ ≤ 1 * (2 * t)⁻¹ := by gcongr; linarith
        _ = (2 * t)⁻¹ := one_mul _
    let K : ℕ := N - M
    have htail : |∑ j ∈ Finset.Ico M (M + K),
        a j * Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t)| ≤ 2 ^ s * t ^ (s - 1) := by
      simp_rw [show ∀ j : ℕ, Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t) = D (j + 1) - D j from
        fun j ↦ by simp [D, Finset.sum_range_succ]]
      rw [abel_sum_identity a D M K]
      have ha_nn (j : ℕ) : 0 ≤ a j := by positivity
      have ha_diff_nn (j : ℕ) : 0 ≤ a j - a (j + 1) := sub_nonneg.mpr <|
        Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (neg_nonpos.mpr hs0.le)
      have h1 : |a (M + K) * D (M + K) - a M * D M +
          ∑ j ∈ Finset.Ico M (M + K), (a j - a (j + 1)) * D (j + 1)| ≤
          (a (M + K) + a M + ∑ j ∈ Finset.Ico M (M + K), (a j - a (j + 1))) * (2 * t)⁻¹ := by
        have hstep : |a (M + K) * D (M + K) - a M * D M +
            ∑ j ∈ Finset.Ico M (M + K), (a j - a (j + 1)) * D (j + 1)| ≤
            a (M + K) * (2 * t)⁻¹ + a M * (2 * t)⁻¹ +
              ∑ j ∈ Finset.Ico M (M + K), (a j - a (j + 1)) * (2 * t)⁻¹ := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, abs_of_nonneg (ha_nn _)]; gcongr; exact hD_bd _
          · rw [abs_mul, abs_of_nonneg (ha_nn _)]; gcongr; exact hD_bd _
          · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (ha_diff_nn j)]
            exact mul_le_mul_of_nonneg_left (hD_bd _) (ha_diff_nn j)
        rw [add_mul, add_mul, Finset.sum_mul]
        exact hstep
      rw [sum_Ico_sub_succ a M K,
        show (a (M + K) + a M + (a M - a (M + K))) * (2 * t)⁻¹ = a M * t⁻¹ by
          field_simp [ht0.ne']; ring] at h1
      have haM_le : a M ≤ (2 * t) ^ s := by
        calc a M = ((M + 1 : ℕ) : ℝ) ^ (-s) := rfl
          _ ≤ ((2 * t)⁻¹) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hM_gt.le (neg_nonpos.mpr hs0.le)
          _ = (2 * t) ^ s := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
      calc |a (M + K) * D (M + K) - a M * D M +
              ∑ j ∈ Finset.Ico M (M + K), (a j - a (j + 1)) * D (j + 1)|
          ≤ a M * t⁻¹ := h1
        _ ≤ (2 * t) ^ s * t⁻¹ := by gcongr
        _ = 2 ^ s * t ^ (s - 1) := by
            rw [Real.mul_rpow zero_le_two ht0.le, mul_assoc, Real.rpow_sub_one ht0.ne',
              div_eq_mul_inv]
    rw [rieszCosSum, ← Nat.add_sub_of_le hNM.le,
      ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right M K)]
    exact (abs_add_le _ _).trans (by linarith [hhead M le_rfl, htail])

private noncomputable def rieszKernelConst (s : ℝ) : ℝ :=
  2 * (2 * Real.pi) ^ (-s) * (2 ^ (s - 1) / (1 - s) + 2 ^ s)

private lemma rieszKernelConst_pos {s : ℝ} (hs1 : s < 1) : 0 < rieszKernelConst s := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  dsimp only [rieszKernelConst]
  positivity

private lemma abs_rieszKernelTrunc_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (N : ℕ) {t : ℝ}
    (ht0 : t ≠ 0) (ht1 : |t| ≤ 1 / 2) :
    |rieszKernelTrunc s N t| ≤ rieszKernelConst s * |t| ^ (s - 1) := by
  have hcos : |rieszCosSum s N t| ≤ (2 ^ (s - 1) / (1 - s) + 2 ^ s) * |t| ^ (s - 1) := by
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · rw [← rieszCosSum_neg, abs_of_neg hneg]
      exact abs_rieszCosSum_le_of_pos hs0 hs1 N (neg_pos.mpr hneg) (by rwa [abs_of_neg hneg] at ht1)
    · rw [abs_of_pos hpos]
      exact abs_rieszCosSum_le_of_pos hs0 hs1 N hpos (by rwa [abs_of_pos hpos] at ht1)
  have hfac : 0 < 2 * (2 * Real.pi) ^ (-s) := by positivity
  rw [rieszKernelTrunc_eq_factor_mul_rieszCosSum, abs_mul, abs_of_pos hfac, rieszKernelConst,
    mul_assoc (2 * (2 * Real.pi) ^ (-s))]
  exact mul_le_mul_of_nonneg_left hcos hfac.le

private lemma enorm_rieszKernelTrunc_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (N : ℕ) {t : ℝ}
    (ht1 : |t| ≤ 1 / 2) :
    ‖rieszKernelTrunc s N t‖ₑ ≤ ENNReal.ofReal (rieszKernelConst s) * ‖t‖ₑ ^ (s - 1) := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [eNorm_zero, ENNReal.zero_rpow_of_neg (sub_neg.mpr hs1),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (rieszKernelConst_pos hs1)).ne']
    exact le_top
  · have ht_pos : 0 < |t| := abs_pos.mpr ht0
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_pos ht_pos,
      ← ENNReal.ofReal_mul (rieszKernelConst_pos hs1).le]
    exact ENNReal.ofReal_le_ofReal (abs_rieszKernelTrunc_le hs0 hs1 N ht0 ht1)

/-! ### Symmetric Fourier Partial Sums and Convolution Representation -/

private noncomputable def fourierPartialSum (f : UnitAddCircle → ℝ) (N : ℕ)
    (u : UnitAddCircle) : ℝ :=
  (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circleFourierCoeff f k * fourier (T := 1) k u).re

private lemma continuous_fourierPartialSum (f : UnitAddCircle → ℝ) (N : ℕ) :
    Continuous (fourierPartialSum f N) := by
  change Continuous fun u ↦
    (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circleFourierCoeff f k * fourier (T := 1) k u).re
  fun_prop

private lemma sum_Icc_neg_eq_zero_add_pairs {M : Type*} [AddCommMonoid M] (F : ℤ → M) (N : ℕ) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), F k) =
      F 0 + ∑ j ∈ Finset.range N, (F ((j + 1 : ℕ) : ℤ) + F (-((j + 1 : ℕ) : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsub : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ))
          (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : ((N + 1 : ℕ) : ℤ) ∉ insert (-((N + 1 : ℕ) : ℤ))
        (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : -((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsub, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Finset.sum_range_succ]
    ac_rfl

private lemma volume_unitAddCircle_eq_haar' :
    (volume : Measure UnitAddCircle) = (haarAddCircle : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma fourier_sub_eq_mul_neg (m : ℤ) (u y : UnitAddCircle) :
    fourier (T := 1) m (u - y) = fourier (T := 1) (-m) y * fourier (T := 1) m u := by
  rw [fourier_apply, smul_sub, sub_eq_add_neg, toCircle_add, Circle.coe_mul, ← fourier_apply,
    fourier_neg', ← fourier_neg, mul_comm]

private lemma circleFourierCoeff_zero_eq_zero_of_integral_eq_zero {f : UnitAddCircle → ℝ}
    (hmean : (∫ x : UnitAddCircle, f x) = 0) : circleFourierCoeff f 0 = 0 := by
  rw [circleFourierCoeff_def, fourierCoeff]
  simp only [neg_zero, fourier_zero, one_smul, ← volume_unitAddCircle_eq_haar',
    integral_complex_ofReal, hmean, Complex.ofReal_zero]

private lemma circleFourierCoeff_eq_rpow_neg_mul_circleFracLaplacian {s : ℝ}
    {f : UnitAddCircle → ℝ}
    (hdom : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) f)
    {k : ℤ} (hk : k ≠ 0) :
    circleFourierCoeff f k =
      (((2 * Real.pi * |(k : ℝ)|) ^ (-s) : ℝ) : ℂ) *
        circleFourierCoeff (circleFracLaplacian s f) k := by
  rw [circleFracLaplacian_def,
    circleFourierCoeff_circleMultiplier (fracLaplacianSymbol_conj_symm s) hdom k,
    fracLaplacianSymbol_apply, ← mul_assoc, ← Complex.ofReal_mul]
  have hpos : 0 < 2 * Real.pi * |(k : ℝ)| := by
    have : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk; positivity
  rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

private lemma fourierPartialSum_eq_integral_circleRieszKernelTrunc {s : ℝ} {f : UnitAddCircle → ℝ}
    (hmean : (∫ x : UnitAddCircle, f x) = 0)
    (hdom : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) f)
    (N : ℕ) (u : UnitAddCircle) :
    fourierPartialSum f N u =
      ∫ y : UnitAddCircle, circleRieszKernelTrunc s N (u - y) * circleFracLaplacian s f y := by
  let g := circleFracLaplacian s f
  have hg2 : MemLp g 2 volume := by
    rw [show g = circleMultiplier (fun k ↦ (fracLaplacianSymbol s k : ℂ)) f from
      circleFracLaplacian_def s f]
    exact memLp_circleMultiplier_two _ _
  have hg_int : Integrable g volume := hg2.integrable one_le_two
  have hg_int_haar : Integrable g haarAddCircle := volume_unitAddCircle_eq_haar' ▸ hg_int
  have hpair (j : ℕ) :
      (circleFourierCoeff f ((j + 1 : ℕ) : ℤ) * fourier (T := 1) ((j + 1 : ℕ) : ℤ) u +
        circleFourierCoeff f (-((j + 1 : ℕ) : ℤ)) *
          fourier (T := 1) (-((j + 1 : ℕ) : ℤ)) u).re =
      2 * (2 * Real.pi * ((j + 1 : ℕ) : ℝ)) ^ (-s) *
        ∫ y : UnitAddCircle, cosMode ((j + 1 : ℕ) : ℤ) (u - y) * g y := by
    let m : ℤ := ((j + 1 : ℕ) : ℤ)
    have hm_ne : m ≠ 0 := by positivity
    have hm_abs : |(m : ℝ)| = ((j + 1 : ℕ) : ℝ) := by
      simp only [m, Int.cast_natCast]
      exact abs_of_pos (by positivity)
    have hconj : circleFourierCoeff f (-m) * fourier (T := 1) (-m) u =
        conj (circleFourierCoeff f m * fourier (T := 1) m u) := by
      rw [circleFourierCoeff_neg_freq, fourier_neg, map_mul]
    rw [hconj, Complex.add_conj, Complex.ofReal_re,
      circleFourierCoeff_eq_rpow_neg_mul_circleFracLaplacian hdom hm_ne, hm_abs, mul_assoc,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_assoc]
    refine congr_arg ((2 * (2 * Real.pi * ((j + 1 : ℕ) : ℝ)) ^ (-s)) * ·) ?_
    have hcoeff : circleFourierCoeff g m * fourier (T := 1) m u =
        ∫ y : UnitAddCircle, fourier (T := 1) m (u - y) * (g y : ℂ) ∂haarAddCircle := by
      rw [circleFourierCoeff_def, fourierCoeff, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [smul_eq_mul, fourier_sub_eq_mul_neg]
      ring
    have hintC : Integrable (fun y : UnitAddCircle ↦ fourier (T := 1) m (u - y) * (g y : ℂ))
        haarAddCircle := by
      have hgC : Integrable (fun y : UnitAddCircle ↦ (g y : ℂ)) haarAddCircle :=
        Complex.ofRealCLM.integrable_comp hg_int_haar
      have hcont : Continuous (fun y : UnitAddCircle ↦ fourier (T := 1) m (u - y)) :=
        (fourier (T := 1) m).continuous.comp (continuous_const.sub continuous_id)
      refine Integrable.bdd_mul (c := 1) hgC hcont.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      simp [fourier_apply]
    rw [hcoeff, volume_unitAddCircle_eq_haar', ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hintC]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, cosMode_apply]
    rfl
  rw [fourierPartialSum, sum_Icc_neg_eq_zero_add_pairs,
    circleFourierCoeff_zero_eq_zero_of_integral_eq_zero hmean, zero_mul, zero_add,
    Complex.re_sum]
  simp_rw [hpair, circleRieszKernelTrunc, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc, integral_const_mul]
    rfl
  · intro j _
    have hcont : Continuous (fun y : UnitAddCircle ↦
        2 * ((2 * Real.pi * ((j + 1 : ℕ) : ℝ)) ^ (-s) *
          cosMode ((j + 1 : ℕ) : ℤ) (u - y))) :=
      continuous_const.mul (continuous_const.mul
        ((continuous_cosMode _).comp (continuous_const.sub continuous_id)))
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    refine (Integrable.bdd_mul hg_int hcont.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hB y (mem_univ y))).congr (Eventually.of_forall fun y ↦ ?_)
    ring

/-! ### Pointwise Domination by `TauCeti.rieszPotential` and Uniform $L^q$ Bound -/

private noncomputable def periodicLiftWindow (g : UnitAddCircle → ℝ) : ℝ → ℝ :=
  (Ioc (-1 : ℝ) 1).indicator (fun t : ℝ ↦ g (t : UnitAddCircle))

private lemma enorm_fourierPartialSum_le_rieszPotential {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {f : UnitAddCircle → ℝ} (hmean : (∫ x : UnitAddCircle, f x) = 0)
    (hdom : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) f)
    (N : ℕ) {x : ℝ} (hx : x ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)) :
    ‖fourierPartialSum f N (x : UnitAddCircle)‖ₑ ≤
      ENNReal.ofReal (rieszKernelConst s) *
        TauCeti.rieszPotential volume s (periodicLiftWindow (circleFracLaplacian s f)) x := by
  let g := circleFracLaplacian s f
  rw [fourierPartialSum_eq_integral_circleRieszKernelTrunc hmean hdom N (x : UnitAddCircle),
    ← UnitAddCircle.integral_preimage (x - 1 / 2)]
  calc ‖∫ t in Ioc (x - 1 / 2) (x - 1 / 2 + 1),
          circleRieszKernelTrunc s N ((x : UnitAddCircle) - (t : UnitAddCircle)) *
            g (t : UnitAddCircle)‖ₑ
      ≤ ∫⁻ t in Ioc (x - 1 / 2) (x - 1 / 2 + 1),
          ‖circleRieszKernelTrunc s N ((x : UnitAddCircle) - (t : UnitAddCircle)) *
            g (t : UnitAddCircle)‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t in Ioc (x - 1 / 2) (x - 1 / 2 + 1),
          ENNReal.ofReal (rieszKernelConst s) *
            (‖x - t‖ₑ ^ (s - (Module.finrank ℝ ℝ : ℝ)) * ‖periodicLiftWindow g t‖ₑ) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
        have hsub : ((x : UnitAddCircle) - (t : UnitAddCircle)) =
            ((x - t : ℝ) : UnitAddCircle) := (QuotientAddGroup.mk_sub _ x t).symm
        have hxt_abs : |x - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have ht_mem : t ∈ Ioc (-1 : ℝ) 1 := ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
        rw [hsub, circleRieszKernelTrunc_coe, eNorm_mul,
          show periodicLiftWindow g t = g (t : UnitAddCircle) by
            simp [periodicLiftWindow, ht_mem],
          Module.finrank_self, Nat.cast_one, ← mul_assoc]
        gcongr
        exact enorm_rieszKernelTrunc_le hs0 hs1 N hxt_abs
    _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (rieszKernelConst s) *
          (‖x - t‖ₑ ^ (s - (Module.finrank ℝ ℝ : ℝ)) * ‖periodicLiftWindow g t‖ₑ) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (rieszKernelConst s) *
          TauCeti.rieszPotential volume s (periodicLiftWindow g) x := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, TauCeti.rieszPotential_def]

private lemma eLpNorm_periodicLiftWindow_two_le {g : UnitAddCircle → ℝ}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (periodicLiftWindow g) 2 (volume : Measure ℝ) ≤ 2 * eLpNorm g 2 volume := by
  let h : ℝ → ℝ := fun t ↦ g (t : UnitAddCircle)
  have hmp1 : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Ioc (-1 : ℝ) 0)) volume := by
    simpa only [neg_add_cancel] using UnitAddCircle.measurePreserving_mk (-1)
  have hmp2 : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Ioc (0 : ℝ) 1)) volume := by
    simpa only [zero_add] using UnitAddCircle.measurePreserving_mk 0
  have hsplit : periodicLiftWindow g =
      (Ioc (-1 : ℝ) 0).indicator h + (Ioc (0 : ℝ) 1).indicator h := by
    ext t
    simp only [periodicLiftWindow, h, Pi.add_apply, Set.indicator_apply, Set.mem_Ioc]
    split_ifs <;> grind
  have hnorm1 : eLpNorm ((Ioc (-1 : ℝ) 0).indicator h) 2 volume = eLpNorm g 2 volume := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]
    exact eLpNorm_comp_measurePreserving hg hmp1
  have hnorm2 : eLpNorm ((Ioc (0 : ℝ) 1).indicator h) 2 volume = eLpNorm g 2 volume := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]
    exact eLpNorm_comp_measurePreserving hg hmp2
  calc eLpNorm (periodicLiftWindow g) 2 volume
      = eLpNorm ((Ioc (-1 : ℝ) 0).indicator h + (Ioc (0 : ℝ) 1).indicator h) 2 volume := by
        rw [hsplit]
    _ ≤ eLpNorm ((Ioc (-1 : ℝ) 0).indicator h) 2 volume +
          eLpNorm ((Ioc (0 : ℝ) 1).indicator h) 2 volume := eLpNorm_add_le one_le_two
    _ = 2 * eLpNorm g 2 volume := by rw [hnorm1, hnorm2, two_mul]

private lemma tendsto_Icc_neg_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup Int.natAbs, fun n hn k hk ↦ ?_⟩
  rw [Finset.mem_Icc]
  have hk_le : k.natAbs ≤ n := (Finset.le_sup (f := Int.natAbs) hk).trans hn
  omega

private lemma tendstoInMeasure_fourierPartialSum {f : UnitAddCircle → ℝ}
    (hf2 : MemLp f 2 volume) :
    TendstoInMeasure (volume : Measure UnitAddCircle) (fourierPartialSum f) atTop f := by
  have hf2_haar : MemLp f 2 haarAddCircle := volume_unitAddCircle_eq_haar' ▸ hf2
  have hfC : MemLp (fun x : UnitAddCircle ↦ (f x : ℂ)) 2 haarAddCircle :=
    Complex.ofRealCLM.comp_memLp' hf2_haar
  let F : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle) := hfC.toLp _
  have hhasSum : HasSum (fun k : ℤ ↦ fourierCoeff (F : UnitAddCircle → ℂ) k •
      fourierLp (T := 1) 2 k) F := hasSum_fourier_series_L2 F
  have htendLp : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      fourierCoeff (F : UnitAddCircle → ℂ) k • fourierLp (T := 1) 2 k) atTop (𝓝 F) :=
    hhasSum.comp tendsto_Icc_neg_atTop
  have htendE : Tendsto (fun N : ℕ ↦ eLpNorm
      (⇑(∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        fourierCoeff (F : UnitAddCircle → ℂ) k • fourierLp (T := 1) 2 k) -
        fun x : UnitAddCircle ↦ (f x : ℂ)) 2 haarAddCircle) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hfC).mp htendLp
  have hle (N : ℕ) : eLpNorm (fourierPartialSum f N - f) 2 volume ≤
      eLpNorm (⇑(∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        fourierCoeff (F : UnitAddCircle → ℂ) k • fourierLp (T := 1) 2 k) -
        fun x : UnitAddCircle ↦ (f x : ℂ)) 2 haarAddCircle := by
    rw [volume_unitAddCircle_eq_haar']
    have hae_sum : ⇑(∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        fourierCoeff (F : UnitAddCircle → ℂ) k • fourierLp (T := 1) 2 k) =ᵐ[haarAddCircle]
        fun x : UnitAddCircle ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          circleFourierCoeff f k * fourier (T := 1) k x := by
      have h1 := Lp.coeFn_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun k ↦ fourierCoeff (F : UnitAddCircle → ℂ) k • fourierLp (T := 1) 2 k)
      have h2 : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ⇑(fourierCoeff (F : UnitAddCircle → ℂ) k • fourierLp (T := 1) 2 k) =ᵐ[haarAddCircle]
            fun x : UnitAddCircle ↦ circleFourierCoeff f k * fourier (T := 1) k x := by
        intro k _
        have hcoeff : fourierCoeff (F : UnitAddCircle → ℂ) k = circleFourierCoeff f k := by
          rw [circleFourierCoeff_def, fourierCoeff_congr_ae hfC.coeFn_toLp]
        filter_upwards [Lp.coeFn_smul (fourierCoeff (F : UnitAddCircle → ℂ) k)
          (fourierLp (T := 1) 2 k), coeFn_fourierLp (T := 1) 2 k] with x hx1 hx2
        rw [hx1, Pi.smul_apply, hx2, hcoeff, smul_eq_mul]
      filter_upwards [h1, eventuallyEq_sum h2] with x hx1 hx2
      simpa [Finset.sum_apply] using hx1.trans hx2
    refine eLpNorm_mono_ae
      ((continuous_fourierPartialSum f N).aestronglyMeasurable.sub hf2_haar.aestronglyMeasurable) ?_
    filter_upwards [hae_sum] with x hx
    simp only [Pi.sub_apply, fourierPartialSum, hx]
    rw [Real.norm_eq_abs, ← Complex.ofReal_re (f x), ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have htend_real : Tendsto (fun N : ℕ ↦ eLpNorm (fourierPartialSum f N - f) 2 volume)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htendE
      (fun _ ↦ bot_le) hle
  exact tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero htend_real

/-! ### Main Critical Periodic Fractional Sobolev Embedding Theorems -/

/-- Unconditional critical one-dimensional periodic fractional Sobolev embedding on `Set.univ` for
every real exponent $q \ge 2$: every zero-mean profile
$f \in L^2(\mathbb{T}) \cap \mathcal{D}(\Lambda_h^{1/2 - 1/q})$ satisfies $f \in L^q(\mathbb{T})$
and $\|f\|_{L^q(\mathbb{T})} \le C_q \|\Lambda_h^{1/2 - 1/q} f\|_{L^2(\mathbb{T})}$. -/
theorem hardyLittlewood_periodicFractionalSobolevEmbeddingAt {q : ℝ} (hq : 2 ≤ q) :
    PeriodicFractionalSobolevEmbeddingAt Set.univ q := by
  rcases hq.eq_or_lt with rfl | hq2
  · exact periodicFractionalSobolevEmbeddingAt_univ_two
  · have hq_pos : 0 < q := by linarith
    let s : ℝ := 1 / 2 - 1 / q
    have hs0 : 0 < s := by
      simp only [s, sub_pos, one_div]
      exact inv_strictAnti₀ two_pos hq2
    have hs1 : s < 1 := by
      have : 0 < 1 / q := by positivity
      dsimp only [s]
      linarith
    let qnn : ℝ≥0 := ⟨q, hq_pos.le⟩
    have hpq : (qnn : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - s / (Module.finrank ℝ ℝ : ℝ) := by
      simp only [s, NNReal.coe_ofNat, Module.finrank_self, Nat.cast_one, div_one, one_div]
      change q⁻¹ = 2⁻¹ - (2⁻¹ - q⁻¹)
      ring
    obtain ⟨C_R, hC_R⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (E := ℝ) (F := ℝ)
      (volume : Measure ℝ) hs0 (p := 2) (q := qnn) one_lt_two hpq
    let C_tot : ℝ := 2 * rieszKernelConst s * ((C_R : ℝ) + 1)
    have hC_pos : 0 < C_tot := by
      have hK_pos : 0 < rieszKernelConst s := rieszKernelConst_pos hs1
      positivity
    rw [periodicFractionalSobolevEmbeddingAt_iff]
    refine ⟨C_tot, hC_pos, fun f _ hmean hf2 hdom ↦ ?_⟩
    let g := circleFracLaplacian s f
    have hg2 : MemLp g 2 volume := by
      rw [show g = circleMultiplier (fun k ↦ (fracLaplacianSymbol s k : ℂ)) f from
        circleFracLaplacian_def s f]
      exact memLp_circleMultiplier_two _ _
    have hq_eq : ENNReal.ofReal q = (qnn : ℝ≥0∞) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hq_pos.le]; rfl
    have hq_enn_pos : (0 : ℝ≥0∞) < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq_pos
    have hN_bd (N : ℕ) : eLpNorm (fourierPartialSum f N) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C_tot * eLpNorm g 2 volume := by
      have hmp := UnitAddCircle.measurePreserving_mk (-(1 / 2 : ℝ))
      have hcontN := continuous_fourierPartialSum f N
      have hcomp_meas : AEStronglyMeasurable
          (fun x : ℝ ↦ fourierPartialSum f N (x : UnitAddCircle))
          (volume.restrict (Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1))) :=
        hcontN.aestronglyMeasurable.comp_measurePreserving hmp
      calc eLpNorm (fourierPartialSum f N) (ENNReal.ofReal q) volume
          = eLpNorm (fun x : ℝ ↦ fourierPartialSum f N (x : UnitAddCircle)) (ENNReal.ofReal q)
              (volume.restrict (Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1))) :=
            (eLpNorm_comp_measurePreserving hcontN.aestronglyMeasurable hmp).symm
        _ ≤ eLpNorm (fun x : ℝ ↦ ENNReal.ofReal (rieszKernelConst s) *
              TauCeti.rieszPotential volume s (periodicLiftWindow g) x) (ENNReal.ofReal q)
              (volume.restrict (Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1))) := by
            refine eLpNorm_mono_eNorm_ae hcomp_meas ?_
            refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
            have hx' : x ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := ⟨hx.1, by linarith [hx.2]⟩
            simpa only [eNorm_eq_self] using
              enorm_fourierPartialSum_le_rieszPotential hs0 hs1 hmean hdom N hx'
        _ ≤ eLpNorm (fun x : ℝ ↦ ENNReal.ofReal (rieszKernelConst s) *
              TauCeti.rieszPotential volume s (periodicLiftWindow g) x) (ENNReal.ofReal q)
              (volume : Measure ℝ) := eLpNorm_restrict_le _ _ _ _
        _ = ENNReal.ofReal (rieszKernelConst s) *
              eLpNorm (TauCeti.rieszPotential volume s (periodicLiftWindow g)) (ENNReal.ofReal q)
                volume := eLpNorm_const_mul_ennreal_of_pos hq_enn_pos
        _ ≤ ENNReal.ofReal (rieszKernelConst s) *
              ((C_R : ℝ≥0∞) * eLpNorm (periodicLiftWindow g) 2 volume) := by
            rw [hq_eq]; gcongr; exact hC_R (periodicLiftWindow g)
        _ ≤ ENNReal.ofReal (rieszKernelConst s) *
              ((C_R : ℝ≥0∞) * (2 * eLpNorm g 2 volume)) := by
            gcongr; exact eLpNorm_periodicLiftWindow_two_le hg2.aestronglyMeasurable
        _ ≤ ENNReal.ofReal C_tot * eLpNorm g 2 volume := by
            have hconst_le : ENNReal.ofReal (rieszKernelConst s) * (C_R : ℝ≥0∞) * 2 ≤
                ENNReal.ofReal C_tot := by
              rw [show (C_R : ℝ≥0∞) = ENNReal.ofReal (C_R : ℝ) from
                (ENNReal.ofReal_coe_nnreal).symm,
                show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul (rieszKernelConst_pos hs1).le,
                ← ENNReal.ofReal_mul (mul_nonneg (rieszKernelConst_pos hs1).le C_R.coe_nonneg)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hK_nn : 0 ≤ rieszKernelConst s := (rieszKernelConst_pos hs1).le
              dsimp only [C_tot]
              nlinarith
            calc ENNReal.ofReal (rieszKernelConst s) * ((C_R : ℝ≥0∞) * (2 * eLpNorm g 2 volume))
                = (ENNReal.ofReal (rieszKernelConst s) * (C_R : ℝ≥0∞) * 2) *
                    eLpNorm g 2 volume := by ring
              _ ≤ ENNReal.ofReal C_tot * eLpNorm g 2 volume := by gcongr
    have heLp_le : eLpNorm f (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C_tot * eLpNorm g 2 volume :=
      eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hN_bd)
        (tendstoInMeasure_fourierPartialSum hf2)
        (fun N ↦ (continuous_fourierPartialSum f N).aestronglyMeasurable)
    have hmem_q : MemLp f (ENNReal.ofReal q) volume :=
      heLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg2.eLpNorm_lt_top)
    refine ⟨hmem_q, ?_⟩
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg2.eLpNorm_lt_top.ne) heLp_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] at htoReal
    exact htoReal

/-- Unconditional proof of `HardyLittlewoodPeriodicSobolevStatement` on `UnitAddCircle`. -/
theorem hardyLittlewoodPeriodicSobolevStatement : HardyLittlewoodPeriodicSobolevStatement :=
  hardyLittlewoodPeriodicSobolevStatement_iff.mpr fun _ hq ↦
    hardyLittlewood_periodicFractionalSobolevEmbeddingAt hq

/-- Unconditional critical periodic fractional Sobolev embedding on any profile class $\mathcal{F}$
of real-valued profiles on `UnitAddCircle`. -/
theorem hardyLittlewood_periodicFractionalSobolevEmbedding (ℱ : Set (UnitAddCircle → ℝ)) :
    PeriodicFractionalSobolevEmbedding ℱ :=
  hardyLittlewoodPeriodicSobolevStatement.periodicFractionalSobolevEmbedding ℱ

/-- Unconditional nonzero-order critical periodic fractional Sobolev embedding ($s > 0$, $q \ge 2$)
without a zero-mean hypothesis: there exists $C > 0$ such that every
$g \in \mathcal{D}(\Lambda_h^s) \cap \mathcal{D}(\Lambda_h^{s + 1/2 - 1/q})$ satisfies
$\Lambda_h^s g \in L^q(\mathbb{T})$ and
$\|\Lambda_h^s g\|_{L^q(\mathbb{T})} \le C \|\Lambda_h^{s + 1/2 - 1/q} g\|_{L^2(\mathbb{T})}$. -/
theorem exists_lpNorm_circleFracLaplacian_sobolev_bound {s q : ℝ} (hs : 0 < s) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : UnitAddCircle → ℝ,
      MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) g →
      MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol (s + (1 / 2 - 1 / q)) k : ℂ)) g →
      MemLp (circleFracLaplacian s g) (ENNReal.ofReal q) (volume : Measure UnitAddCircle) ∧
        lpNorm (circleFracLaplacian s g) (ENNReal.ofReal q) (volume : Measure UnitAddCircle) ≤
          C * lpNorm (circleFracLaplacian (s + (1 / 2 - 1 / q)) g) 2
            (volume : Measure UnitAddCircle) :=
  hardyLittlewoodPeriodicSobolevStatement.exists_fracLaplacian_bound hs hq

/-- $L^q(\mathbb{T})$ membership corollary of the critical periodic fractional Sobolev embedding:
every zero-mean profile $f \in L^2(\mathbb{T}) \cap \mathcal{D}(\Lambda_h^{1/2 - 1/q})$ with
$q \ge 2$ belongs to $L^q(\mathbb{T})$. -/
theorem memLp_of_memCircleMultiplierDomain_sobolev {q : ℝ} (hq : 2 ≤ q)
    {f : UnitAddCircle → ℝ} (hmean : (∫ x : UnitAddCircle, f x) = 0) (hf2 : MemLp f 2 volume)
    (hdom : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol (1 / 2 - 1 / q) k : ℂ)) f) :
    MemLp f (ENNReal.ofReal q) volume := by
  obtain ⟨_, _, hbd⟩ := (periodicFractionalSobolevEmbeddingAt_iff Set.univ q).mp
    (hardyLittlewood_periodicFractionalSobolevEmbeddingAt hq)
  exact (hbd f (mem_univ f) hmean hf2 hdom).1

end FractionalPrimitiveEquations

end PeriodicSobolev
