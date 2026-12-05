module

public import PaperLib.Analysis.QCalculus.Bessel

/-!
# Jackson and Third $q$-Trigonometric Functions

Reusable Layer 3 theory of the three canonical $q$-analogues of sine and cosine over normed and
complete nontrivially normed fields, built on `QAnalogue.qFactorial`, `QCalculus.qGammaNat`,
`QCalculus.qDeriv`, `QCalculus.qDerivInv`, and `PaperLib.Analysis.QCalculus.Bessel`:

1. **First Jackson pair ($\sin_q z, \cos_q z$)**: `qSin1`, `qCos1`, converging on
   $\lVert z \rVert \lVert 1 - q \rVert < 1$ for $\lVert q \rVert < 1$, with
   $D_q \sin_q z = \cos_q z$, $D_q \cos_q z = -\sin_q z$,
   $D_{q^{-1}} \sin_q z = \cos_q(z / q)$, $D_{q^{-1}} \cos_q z = -\sin_q(z / q)$, and
   $D_q^2 y + y = 0$.
2. **Second Jackson pair ($S_q z, C_q z$)**: `qSin2`, `qCos2`, entire for $\lVert q \rVert < 1$,
   with $D_q S_q z = C_q(qz)$, $D_q C_q z = -S_q(qz)$, $D_{q^{-1}} S_q z = C_q z$,
   $D_{q^{-1}} C_q z = -S_q z$, and $D_{q^{-1}}^2 y + y = 0$.
3. **Third $q$-trigonometric pair ($\sin(z; q), \cos(z; q)$)**: `qSin3`, `qCos3`, entire for
   $\lVert q \rVert < 1$, with $D_q \sin(z; q) = \cos(s z; q)$, $D_q \cos(z; q) = -s \sin(s z; q)$,
   $D_{q^{-1}} \sin(z; q) = \cos(s^{-1} z; q)$, $D_{q^{-1}} \cos(z; q) = -s \sin(s^{-1} z; q)$
   whenever $s^2 = q$ (specialized to $s = \sqrt{q}$ on $\mathbb{R}$ for $0 < q < 1$), and the
   square-root-free equation $q^{-1} D_{q^{-1}} D_q y(z) + y(z) = 0$ on all of `𝕜`.
4. **Half-integer Jackson $q$-Bessel representations**: exact identities expressing all three real
   $q$-trigonometric pairs in terms of $J_{\pm 1/2}^{(1)}$, $J_{\pm 1/2}^{(2)}$, and
   $J_{\pm 1/2}^{(3)}$ at base $q^2$ for $0 < q < 1$ and $0 < x$.

## Main declarations

* `QCalculus.qSin1`, `QCalculus.qCos1`, `QCalculus.qSin2`, `QCalculus.qCos2`, `QCalculus.qSin3`,
  `QCalculus.qCos3` and their `_def`, `_zero`, `_neg` APIs.
* `QCalculus.summable_qSin1_term`, `QCalculus.summable_qCos1_term`,
  `QCalculus.summable_qSin2_term`, `QCalculus.summable_qCos2_term`,
  `QCalculus.summable_qSin3_term`, `QCalculus.summable_qCos3_term`.
* `QCalculus.hasDerivAt_qSin1_zero`, `QCalculus.hasDerivAt_qCos1_zero`,
  `QCalculus.hasDerivAt_qSin2_zero`, `QCalculus.hasDerivAt_qCos2_zero`,
  `QCalculus.hasDerivAt_qSin3_zero`, `QCalculus.hasDerivAt_qCos3_zero`.
* `QCalculus.qDeriv_qSin1`, `QCalculus.qDeriv_qCos1`, `QCalculus.qDerivInv_qSin1`,
  `QCalculus.qDerivInv_qCos1`, `QCalculus.qDeriv_qSin2`, `QCalculus.qDeriv_qCos2`,
  `QCalculus.qDerivInv_qSin2`, `QCalculus.qDerivInv_qCos2`, `QCalculus.qDeriv_qSin3`,
  `QCalculus.qDeriv_qCos3`, `QCalculus.qDerivInv_qSin3`, `QCalculus.qDerivInv_qCos3`,
  `QCalculus.qDeriv_qSin3_real`, `QCalculus.qDeriv_qCos3_real`, `QCalculus.qDerivInv_qSin3_real`,
  `QCalculus.qDerivInv_qCos3_real`.
* `QCalculus.qDeriv_qDeriv_qSin1`, `QCalculus.qDeriv_qDeriv_qCos1`,
  `QCalculus.qDerivInv_qDerivInv_qSin2`, `QCalculus.qDerivInv_qDerivInv_qCos2`,
  `QCalculus.qDiff_qSin3`, `QCalculus.qDiff_qCos3`, `QCalculus.isQDiffSolutionI_qSin3`,
  `QCalculus.isQDiffSolutionI_qCos3`, `QCalculus.isQDiffSolutionII_qSin3`,
  `QCalculus.isQDiffSolutionII_qCos3`.
* `QCalculus.qSin1_eq_jacksonQBessel1`, `QCalculus.qCos1_eq_jacksonQBessel1`,
  `QCalculus.qSin2_eq_jacksonQBessel2`, `QCalculus.qCos2_eq_jacksonQBessel2`,
  `QCalculus.qSin3_eq_jacksonQBessel3`, `QCalculus.qCos3_eq_jacksonQBessel3`.
-/

@[expose] public section

namespace QCalculus

/-! ### Internal odd/even $q$-factorial power-series engine -/

section SeriesEngine

private noncomputable def oddQSeries {𝕜 : Type*} [NormedField 𝕜]
    (q : 𝕜) (c : ℕ → 𝕜) (z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, c n * z ^ (2 * n + 1) / QAnalogue.qFactorial q (2 * n + 1)

private noncomputable def evenQSeries {𝕜 : Type*} [NormedField 𝕜]
    (q : 𝕜) (c : ℕ → 𝕜) (z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, c n * z ^ (2 * n) / QAnalogue.qFactorial q (2 * n)

private lemma oddQSeries_zero {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (c : ℕ → 𝕜) :
    oddQSeries q c 0 = 0 := by simp [oddQSeries]

private lemma evenQSeries_zero {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (c : ℕ → 𝕜) :
    evenQSeries q c 0 = c 0 := by
  rw [evenQSeries, tsum_eq_single 0]
  · simp
  · intro n hn; simp [Nat.mul_ne_zero two_ne_zero hn]

private lemma oddQSeries_neg {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (c : ℕ → 𝕜) (z : 𝕜) :
    oddQSeries q c (-z) = -oddQSeries q c z := by
  rw [oddQSeries, oddQSeries, ← tsum_neg]
  exact tsum_congr fun n ↦ by rw [Odd.neg_pow ⟨n, rfl⟩]; ring

private lemma evenQSeries_neg {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (c : ℕ → 𝕜) (z : 𝕜) :
    evenQSeries q c (-z) = evenQSeries q c z :=
  tsum_congr fun n ↦ by rw [Even.neg_pow ⟨n, two_mul n⟩]

private lemma norm_mul_one_sub_lt_one {𝕜 : Type*} [NormedField 𝕜] {q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ * ‖1 - q‖ < 1) : ‖q * z‖ * ‖1 - q‖ < 1 := by
  rw [norm_mul, mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg z) (norm_nonneg _)) hq.le).trans_lt hz

private lemma eventually_norm_mul_one_sub_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) : ∀ᶠ t : 𝕜 in nhds 0, ‖t‖ * ‖1 - q‖ < 1 := by
  have h1q : 0 < ‖1 - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by simp [← h] at hq)
  filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) (show 0 < 1 / ‖1 - q‖ by positivity)] with t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  exact (lt_div_iff₀ h1q).mp ht

private lemma sq_le_two_mul_sq_sub (n : ℕ) : n ^ 2 ≤ 2 * n ^ 2 - n := by
  rcases n with _ | n
  · simp
  · have : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    omega

private lemma exists_norm_inv_qFactorial_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ C > 0, ∀ k : ℕ, ‖(QAnalogue.qFactorial q k)⁻¹‖ ≤ C * ‖1 - q‖ ^ k := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  have htend : Filter.Tendsto (fun k : ℕ ↦ ‖(TauCeti.qPochhammer q q k)⁻¹‖)
      Filter.atTop (nhds ‖(TauCeti.qPochhammerInf q q)⁻¹‖) :=
    ((TauCeti.tendsto_qPochhammer hq q).inv₀
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)).norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let L := ‖(TauCeti.qPochhammerInf q q)⁻¹‖ + 1
  let B := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun k ↦ ‖(TauCeti.qPochhammer q q k)⁻¹‖)
  refine ⟨max L B, lt_of_lt_of_le (by positivity) (le_max_left L B), fun k ↦ ?_⟩
  have hfac : (QAnalogue.qFactorial q k)⁻¹ = (1 - q) ^ k * (TauCeti.qPochhammer q q k)⁻¹ := by
    have hbr := qPochhammer_self_eq_one_sub_pow_mul_qFactorial q k
    field_simp [qFactorial_ne_zero_of_norm_lt_one hq k,
      qPochhammer_self_ne_zero_of_norm_lt_one hq k, pow_ne_zero k h1q]
    linear_combination hbr
  rw [hfac, norm_mul, norm_pow, mul_comm (max L B)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) k)
  by_cases hk : k ≤ N
  · exact (Finset.le_sup' (f := fun j ↦ ‖(TauCeti.qPochhammer q q j)⁻¹‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right L B)
  · have hdist := hN k (le_of_not_ge hk)
    rw [Real.dist_eq] at hdist
    exact (by linarith [(abs_lt.mp hdist).2] : ‖(TauCeti.qPochhammer q q k)⁻¹‖ ≤ L).trans
      (le_max_left L B)

private lemma summable_norm_pow_sq_mul_pow {r a : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ha : 0 ≤ a) :
    Summable fun n : ℕ ↦ r ^ (n ^ 2) * a ^ n := by
  by_cases hrz : r = 0
  · subst hrz
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [zero_pow (pow_ne_zero 2 (Finset.notMem_singleton.mp hn)), zero_mul]
  · have htend : Filter.Tendsto (fun n : ℕ ↦ r ^ n * a) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const a
    refine Summable.of_norm_bounded_eventually
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg ha _))]
    calc r ^ (n ^ 2) * a ^ n = (r ^ n * a) ^ n := by rw [mul_pow, ← pow_mul, sq]
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0 n) ha) hn n

private lemma summable_geom_pow_div_qFactorial {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {R : ℝ} (hR0 : 0 ≤ R) (hR : R * ‖1 - q‖ < 1) (m : ℕ) :
    Summable fun n : ℕ ↦ R ^ (2 * n + m) / ‖QAnalogue.qFactorial q (2 * n + m)‖ := by
  obtain ⟨C, hC, hfac⟩ := exists_norm_inv_qFactorial_le hq
  have hsq : (R * ‖1 - q‖) ^ 2 < 1 :=
    pow_lt_one₀ (mul_nonneg hR0 (norm_nonneg _)) hR two_ne_zero
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (sq_nonneg _) hsq).mul_left (C * (R * ‖1 - q‖) ^ m))
  rw [div_eq_mul_inv, ← norm_inv]
  calc R ^ (2 * n + m) * ‖(QAnalogue.qFactorial q (2 * n + m))⁻¹‖
      ≤ R ^ (2 * n + m) * (C * ‖1 - q‖ ^ (2 * n + m)) := by gcongr; exact hfac (2 * n + m)
    _ = C * (R * ‖1 - q‖) ^ m * ((R * ‖1 - q‖) ^ 2) ^ n := by
        rw [← pow_mul, mul_pow, mul_pow, pow_add, pow_add]; ring

private lemma summable_quad_pow_div_qFactorial {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (e : ℕ → ℕ) (he : ∀ n, n ^ 2 ≤ e n)
    {R : ℝ} (hR0 : 0 ≤ R) (m : ℕ) :
    Summable fun n : ℕ ↦ ‖q‖ ^ e n * R ^ (2 * n + m) / ‖QAnalogue.qFactorial q (2 * n + m)‖ := by
  obtain ⟨C, hC, hfac⟩ := exists_norm_inv_qFactorial_le hq
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_norm_pow_sq_mul_pow (norm_nonneg q) hq
      (sq_nonneg (R * ‖1 - q‖))).mul_left (C * (R * ‖1 - q‖) ^ m))
  rw [div_eq_mul_inv, ← norm_inv]
  have hqe : ‖q‖ ^ e n ≤ ‖q‖ ^ (n ^ 2) := pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)
  calc ‖q‖ ^ e n * R ^ (2 * n + m) * ‖(QAnalogue.qFactorial q (2 * n + m))⁻¹‖
      ≤ ‖q‖ ^ (n ^ 2) * R ^ (2 * n + m) * (C * ‖1 - q‖ ^ (2 * n + m)) := by
        gcongr; exact hfac (2 * n + m)
    _ = C * (R * ‖1 - q‖) ^ m * (‖q‖ ^ (n ^ 2) * ((R * ‖1 - q‖) ^ 2) ^ n) := by
        rw [← pow_mul, mul_pow, mul_pow, pow_add, pow_add]; ring

private lemma hasDerivAt_of_sq_bound {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {a b : 𝕜} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hf0 : f 0 = a)
    (hbound : ∀ z : 𝕜, ‖z‖ ≤ R → ‖f z - a - z * b‖ ≤ M * ‖z‖ ^ 2) :
    HasDerivAt f b 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) (lt_min hR (by positivity : 0 < ε / (M + 1)))]
    with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  simp only [zero_add, smul_eq_mul, hf0]
  have hzε : (M + 1) * ‖z‖ < ε := by
    have hlt := (lt_div_iff₀ (show (0 : ℝ) < M + 1 by linarith)).mp (hz.trans_le (min_le_right _ _))
    linarith
  calc ‖f z - a - z * b‖ ≤ M * ‖z‖ ^ 2 := hbound z (hz.trans_le (min_le_left _ _)).le
    _ = (M * ‖z‖) * ‖z‖ := by ring
    _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg z]) (norm_nonneg z)

private lemma norm_tsum_tail_le {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (c : ℕ → 𝕜) {R : ℝ}
    (hR : 0 < R) (m : ℕ)
    (hs : Summable fun n : ℕ ↦ ‖c n‖ * R ^ (2 * n + m) / ‖QAnalogue.qFactorial q (2 * n + m)‖)
    {z : 𝕜} (hz : ‖z‖ ≤ R) :
    ‖∑' n : ℕ, c (n + 1) * z ^ (2 * n + (m + 2)) / QAnalogue.qFactorial q (2 * n + (m + 2))‖ ≤
      ‖z‖ ^ (m + 2) * ∑' n : ℕ, ‖c (n + 1)‖ * R ^ (2 * n) /
        ‖QAnalogue.qFactorial q (2 * n + (m + 2))‖ := by
  have hs_shift : Summable fun n : ℕ ↦
      ‖c (n + 1)‖ * R ^ (2 * n) / ‖QAnalogue.qFactorial q (2 * n + (m + 2))‖ := by
    refine (((summable_nat_add_iff 1).mpr hs).div_const (R ^ (m + 2))).congr fun n ↦ ?_
    have hRne : R ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) hR.ne'
    rw [show 2 * (n + 1) + m = 2 * n + (m + 2) by omega, pow_add]; field_simp
  have htail : Summable fun n : ℕ ↦
      ‖c (n + 1) * z ^ (2 * n + (m + 2)) / QAnalogue.qFactorial q (2 * n + (m + 2))‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (((summable_nat_add_iff 1).mpr hs).congr fun n ↦ by
        rw [show 2 * (n + 1) + m = 2 * n + (m + 2) by omega])
    rw [norm_div, norm_mul, norm_pow]; gcongr
  calc _ ≤ ∑' n : ℕ, ‖c (n + 1) * z ^ (2 * n + (m + 2)) /
            QAnalogue.qFactorial q (2 * n + (m + 2))‖ := norm_tsum_le_tsum_norm htail
    _ ≤ ∑' n : ℕ, ‖z‖ ^ (m + 2) * (‖c (n + 1)‖ * R ^ (2 * n) /
          ‖QAnalogue.qFactorial q (2 * n + (m + 2))‖) := by
        refine htail.tsum_le_tsum (fun n ↦ ?_) (hs_shift.mul_left _)
        rw [norm_div, norm_mul, norm_pow, pow_add,
          show ‖z‖ ^ (m + 2) * (‖c (n + 1)‖ * R ^ (2 * n) /
              ‖QAnalogue.qFactorial q (2 * n + (m + 2))‖) =
            ‖c (n + 1)‖ * (R ^ (2 * n) * ‖z‖ ^ (m + 2)) /
              ‖QAnalogue.qFactorial q (2 * n + (m + 2))‖ by ring]
        gcongr
    _ = _ := tsum_mul_left

private lemma hasDerivAt_oddQSeries_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (q : 𝕜) (c : ℕ → 𝕜) {R : ℝ} (hR : 0 < R)
    (hs : Summable fun n : ℕ ↦ ‖c n‖ * R ^ (2 * n + 1) / ‖QAnalogue.qFactorial q (2 * n + 1)‖) :
    HasDerivAt (oddQSeries q c) (c 0) 0 := by
  let S := ∑' n : ℕ, ‖c (n + 1)‖ * R ^ (2 * n) / ‖QAnalogue.qFactorial q (2 * n + 3)‖
  have hS : 0 ≤ S := tsum_nonneg fun n ↦ by positivity
  refine hasDerivAt_of_sq_bound hR (mul_nonneg hR.le hS) (oddQSeries_zero q c) fun z hz ↦ ?_
  have hsn : Summable fun n : ℕ ↦ c n * z ^ (2 * n + 1) / QAnalogue.qFactorial q (2 * n + 1) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [norm_div, norm_mul, norm_pow]; gcongr) hs).of_norm
  rw [oddQSeries, hsn.tsum_eq_zero_add]
  simp only [mul_zero, zero_add, pow_one, QAnalogue.qFactorial_one_right, div_one, sub_zero,
    mul_comm (c 0) z, add_sub_cancel_left]
  rw [show (∑' n : ℕ, c (n + 1) * z ^ (2 * (n + 1) + 1) /
      QAnalogue.qFactorial q (2 * (n + 1) + 1)) =
      ∑' n : ℕ, c (n + 1) * z ^ (2 * n + 3) / QAnalogue.qFactorial q (2 * n + 3) from
    tsum_congr fun n ↦ by rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega]]
  calc _ ≤ ‖z‖ ^ 3 * S := norm_tsum_tail_le q c hR 1 hs hz
    _ ≤ R * S * ‖z‖ ^ 2 := by
        rw [show ‖z‖ ^ 3 * S = (‖z‖ * S) * ‖z‖ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz hS) (sq_nonneg ‖z‖)

private lemma hasDerivAt_evenQSeries_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (q : 𝕜) (c : ℕ → 𝕜) {R : ℝ} (hR : 0 < R)
    (hs : Summable fun n : ℕ ↦ ‖c n‖ * R ^ (2 * n) / ‖QAnalogue.qFactorial q (2 * n)‖) :
    HasDerivAt (evenQSeries q c) 0 0 := by
  let S := ∑' n : ℕ, ‖c (n + 1)‖ * R ^ (2 * n) / ‖QAnalogue.qFactorial q (2 * n + 2)‖
  have hS : 0 ≤ S := tsum_nonneg fun n ↦ by positivity
  refine hasDerivAt_of_sq_bound hR hS (evenQSeries_zero q c) fun z hz ↦ ?_
  have hsn : Summable fun n : ℕ ↦ c n * z ^ (2 * n) / QAnalogue.qFactorial q (2 * n) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [norm_div, norm_mul, norm_pow]; gcongr) hs).of_norm
  rw [evenQSeries, hsn.tsum_eq_zero_add]
  simp only [mul_zero, pow_zero, mul_one, QAnalogue.qFactorial_zero, div_one, sub_zero,
    add_sub_cancel_left]
  rw [show (∑' n : ℕ, c (n + 1) * z ^ (2 * (n + 1)) / QAnalogue.qFactorial q (2 * (n + 1))) =
      ∑' n : ℕ, c (n + 1) * z ^ (2 * n + 2) / QAnalogue.qFactorial q (2 * n + 2) from
    tsum_congr fun n ↦ by rw [show 2 * (n + 1) = 2 * n + 2 by omega], mul_comm S]
  exact norm_tsum_tail_le q c hR 0 hs hz

private lemma qDeriv_qFactorial_term {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {z : 𝕜} (hz : z ≠ 0) (a : 𝕜) (k : ℕ) :
    (a * z ^ (k + 1) / QAnalogue.qFactorial q (k + 1) -
        a * (q * z) ^ (k + 1) / QAnalogue.qFactorial q (k + 1)) / ((1 - q) * z) =
      a * z ^ k / QAnalogue.qFactorial q k := by
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq
  have hqi : QAnalogue.qInt q (k + 1) ≠ 0 := qInt_ne_zero_of_norm_lt_one hq (Nat.succ_ne_zero k)
  have hqf : QAnalogue.qFactorial q k ≠ 0 := qFactorial_ne_zero_of_norm_lt_one hq k
  have hpow := qDeriv_pow hq1 (k + 1) z
  rw [qDeriv_of_ne_zero hz, Nat.add_sub_cancel] at hpow
  rw [QAnalogue.qFactorial_succ, ← sub_div, div_div, mul_comm (QAnalogue.qFactorial q k * _),
    ← div_div, ← mul_sub, mul_div_assoc, hpow]
  field_simp [hqi, hqf]

private lemma qDeriv_oddQSeries {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {c : ℕ → 𝕜} {z : 𝕜}
    (hs1 : Summable fun n : ℕ ↦ c n * z ^ (2 * n + 1) / QAnalogue.qFactorial q (2 * n + 1))
    (hs2 : Summable fun n : ℕ ↦ c n * (q * z) ^ (2 * n + 1) / QAnalogue.qFactorial q (2 * n + 1))
    (hd0 : HasDerivAt (oddQSeries q c) (c 0) 0) :
    qDeriv q (oddQSeries q c) z = evenQSeries q c z := by
  by_cases hz : z = 0
  · subst hz; rw [qDeriv_zero, hd0.deriv, evenQSeries_zero]
  · rw [qDeriv_of_ne_zero hz, oddQSeries, oddQSeries, ← hs1.tsum_sub hs2, ← tsum_div_const,
      evenQSeries]
    exact tsum_congr fun n ↦ qDeriv_qFactorial_term hq hz (c n) (2 * n)

private lemma qDeriv_evenQSeries {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {c : ℕ → 𝕜} {z : 𝕜}
    (hs1 : Summable fun n : ℕ ↦ c n * z ^ (2 * n) / QAnalogue.qFactorial q (2 * n))
    (hs2 : Summable fun n : ℕ ↦ c n * (q * z) ^ (2 * n) / QAnalogue.qFactorial q (2 * n))
    (hd0 : HasDerivAt (evenQSeries q c) 0 0) :
    qDeriv q (evenQSeries q c) z = oddQSeries q (fun n ↦ c (n + 1)) z := by
  by_cases hz : z = 0
  · subst hz; rw [qDeriv_zero, hd0.deriv, oddQSeries_zero]
  · rw [qDeriv_of_ne_zero hz, evenQSeries, evenQSeries, ← hs1.tsum_sub hs2, ← tsum_div_const,
      ((hs1.sub hs2).div_const ((1 - q) * z)).tsum_eq_zero_add]
    simp only [mul_zero, pow_zero, mul_one, QAnalogue.qFactorial_zero, div_one, sub_self, zero_div,
      zero_add]
    refine tsum_congr fun n ↦ ?_
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    exact qDeriv_qFactorial_term hq hz (c (n + 1)) (2 * n + 1)

end SeriesEngine

/-! ### Definitions, values at zero, and parity for all three pairs -/

section Defs

variable {𝕜 : Type*} [NormedField 𝕜]

/-- First Jackson $q$-sine $\sin_q z = \sum_{n=0}^{\infty} (-1)^n z^{2n+1} / [2n+1]_q!$. -/
noncomputable def qSin1 (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (-1 : 𝕜) ^ n * z ^ (2 * n + 1) / QAnalogue.qFactorial q (2 * n + 1)

/-- First Jackson $q$-cosine $\cos_q z = \sum_{n=0}^{\infty} (-1)^n z^{2n} / [2n]_q!$. -/
noncomputable def qCos1 (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (-1 : 𝕜) ^ n * z ^ (2 * n) / QAnalogue.qFactorial q (2 * n)

/-- Second Jackson $q$-sine $S_q z = \sum_{n=0}^{\infty} (-1)^n q^{2n^2+n} z^{2n+1} / [2n+1]_q!$. -/
noncomputable def qSin2 (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + n) * z ^ (2 * n + 1) /
    QAnalogue.qFactorial q (2 * n + 1)

/-- Second Jackson $q$-cosine $C_q z = \sum_{n=0}^{\infty} (-1)^n q^{2n^2-n} z^{2n} / [2n]_q!$. -/
noncomputable def qCos2 (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 - n) * z ^ (2 * n) / QAnalogue.qFactorial q (2 * n)

/-- Third $q$-sine $\sin(z; q) = \sum_{n=0}^{\infty} (-1)^n q^{n^2 + n} z^{2n+1} /
\Gamma_q(2n + 2)$. -/
noncomputable def qSin3 (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2 + n) * z ^ (2 * n + 1) / qGammaNat q (2 * n + 2)

/-- Third $q$-cosine $\cos(z; q) = \sum_{n=0}^{\infty} (-1)^n q^{n^2} z^{2n} /
\Gamma_q(2n + 1)$. -/
noncomputable def qCos3 (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2) * z ^ (2 * n) / qGammaNat q (2 * n + 1)

theorem qSin1_def (q z : 𝕜) :
    qSin1 q z = ∑' n : ℕ, (-1 : 𝕜) ^ n * z ^ (2 * n + 1) / QAnalogue.qFactorial q (2 * n + 1) :=
  rfl

theorem qCos1_def (q z : 𝕜) :
    qCos1 q z = ∑' n : ℕ, (-1 : 𝕜) ^ n * z ^ (2 * n) / QAnalogue.qFactorial q (2 * n) := rfl

theorem qSin2_def (q z : 𝕜) :
    qSin2 q z = ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + n) * z ^ (2 * n + 1) /
      QAnalogue.qFactorial q (2 * n + 1) := rfl

theorem qCos2_def (q z : 𝕜) :
    qCos2 q z = ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 - n) * z ^ (2 * n) /
      QAnalogue.qFactorial q (2 * n) := rfl

theorem qSin3_def (q z : 𝕜) :
    qSin3 q z = ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2 + n) * z ^ (2 * n + 1) /
      qGammaNat q (2 * n + 2) := rfl

theorem qCos3_def (q z : 𝕜) :
    qCos3 q z = ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2) * z ^ (2 * n) / qGammaNat q (2 * n + 1) := rfl

private lemma qSin1_eq_oddQSeries (q : 𝕜) : qSin1 q = oddQSeries q (fun n ↦ (-1 : 𝕜) ^ n) := rfl

private lemma qCos1_eq_evenQSeries (q : 𝕜) : qCos1 q = evenQSeries q (fun n ↦ (-1 : 𝕜) ^ n) := rfl

private lemma qSin2_eq_oddQSeries (q : 𝕜) :
    qSin2 q = oddQSeries q (fun n ↦ (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + n)) := rfl

private lemma qCos2_eq_evenQSeries (q : 𝕜) :
    qCos2 q = evenQSeries q (fun n ↦ (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 - n)) := rfl

private lemma qSin3_eq_oddQSeries (q : 𝕜) :
    qSin3 q = oddQSeries q (fun n ↦ (-1 : 𝕜) ^ n * q ^ (n ^ 2 + n)) := by
  ext z; exact tsum_congr fun n ↦ by rw [qGammaNat_succ]

private lemma qCos3_eq_evenQSeries (q : 𝕜) :
    qCos3 q = evenQSeries q (fun n ↦ (-1 : 𝕜) ^ n * q ^ (n ^ 2)) := by
  ext z; exact tsum_congr fun n ↦ by rw [qGammaNat_succ]

@[simp, grind =] theorem qSin1_zero (q : 𝕜) : qSin1 q 0 = 0 := oddQSeries_zero q _

@[simp, grind =] theorem qCos1_zero (q : 𝕜) : qCos1 q 0 = 1 := by
  rw [qCos1_eq_evenQSeries, evenQSeries_zero]; simp

@[simp, grind =] theorem qSin1_neg (q z : 𝕜) : qSin1 q (-z) = -qSin1 q z := oddQSeries_neg q _ z

@[simp, grind =] theorem qCos1_neg (q z : 𝕜) : qCos1 q (-z) = qCos1 q z := evenQSeries_neg q _ z

@[simp, grind =] theorem qSin2_zero (q : 𝕜) : qSin2 q 0 = 0 := oddQSeries_zero q _

@[simp, grind =] theorem qCos2_zero (q : 𝕜) : qCos2 q 0 = 1 := by
  rw [qCos2_eq_evenQSeries, evenQSeries_zero]; simp

@[simp, grind =] theorem qSin2_neg (q z : 𝕜) : qSin2 q (-z) = -qSin2 q z := oddQSeries_neg q _ z

@[simp, grind =] theorem qCos2_neg (q z : 𝕜) : qCos2 q (-z) = qCos2 q z := evenQSeries_neg q _ z

@[simp, grind =] theorem qSin3_zero (q : 𝕜) : qSin3 q 0 = 0 := by
  rw [qSin3_eq_oddQSeries, oddQSeries_zero]

@[simp, grind =] theorem qCos3_zero (q : 𝕜) : qCos3 q 0 = 1 := by
  rw [qCos3_eq_evenQSeries, evenQSeries_zero]; simp

@[simp, grind =] theorem qSin3_neg (q z : 𝕜) : qSin3 q (-z) = -qSin3 q z := by
  rw [qSin3_eq_oddQSeries, oddQSeries_neg]

@[simp, grind =] theorem qCos3_neg (q z : 𝕜) : qCos3 q (-z) = qCos3 q z := by
  rw [qCos3_eq_evenQSeries, evenQSeries_neg]

end Defs

/-! ### Absolute summability -/

section Convergence

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Absolute summability of `QCalculus.qSin1` for $\lVert q \rVert < 1$ and
$\lVert z \rVert \lVert 1 - q \rVert < 1$. -/
theorem summable_qSin1_term {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ * ‖1 - q‖ < 1) :
    Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * z ^ (2 * n + 1) / QAnalogue.qFactorial q (2 * n + 1) :=
  ((summable_geom_pow_div_qFactorial hq (norm_nonneg z) hz 1).congr fun n ↦ by
    simp [norm_div, norm_mul, norm_pow]).of_norm

/-- Absolute summability of `QCalculus.qCos1` for $\lVert q \rVert < 1$ and
$\lVert z \rVert \lVert 1 - q \rVert < 1$. -/
theorem summable_qCos1_term {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ * ‖1 - q‖ < 1) :
    Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * z ^ (2 * n) / QAnalogue.qFactorial q (2 * n) :=
  ((summable_geom_pow_div_qFactorial hq (norm_nonneg z) hz 0).congr fun n ↦ by
    simp [norm_div, norm_mul, norm_pow]).of_norm

/-- Entire absolute summability of `QCalculus.qSin2` for $\lVert q \rVert < 1$ and any $z$. -/
theorem summable_qSin2_term {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦
      (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + n) * z ^ (2 * n + 1) /
        QAnalogue.qFactorial q (2 * n + 1) :=
  ((summable_quad_pow_div_qFactorial hq (fun n ↦ 2 * n ^ 2 + n) (fun n ↦ by nlinarith)
    (norm_nonneg z) 1).congr fun n ↦ by simp [norm_div, norm_mul, norm_pow]).of_norm

/-- Entire absolute summability of `QCalculus.qCos2` for $\lVert q \rVert < 1$ and any $z$. -/
theorem summable_qCos2_term {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦
      (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 - n) * z ^ (2 * n) / QAnalogue.qFactorial q (2 * n) :=
  ((summable_quad_pow_div_qFactorial hq (fun n ↦ 2 * n ^ 2 - n) sq_le_two_mul_sq_sub
    (norm_nonneg z) 0).congr fun n ↦ by simp [norm_div, norm_mul, norm_pow]).of_norm

/-- Entire absolute summability of `QCalculus.qSin3` for $\lVert q \rVert < 1$ and any $z$. -/
theorem summable_qSin3_term {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦
      (-1 : 𝕜) ^ n * q ^ (n ^ 2 + n) * z ^ (2 * n + 1) / qGammaNat q (2 * n + 2) :=
  ((summable_quad_pow_div_qFactorial hq (fun n ↦ n ^ 2 + n) (fun n ↦ Nat.le_add_right _ _)
    (norm_nonneg z) 1).congr fun n ↦ by
      simp [qGammaNat_succ, norm_div, norm_mul, norm_pow]).of_norm

/-- Entire absolute summability of `QCalculus.qCos3` for $\lVert q \rVert < 1$ and any $z$. -/
theorem summable_qCos3_term {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦
      (-1 : 𝕜) ^ n * q ^ (n ^ 2) * z ^ (2 * n) / qGammaNat q (2 * n + 1) :=
  ((summable_quad_pow_div_qFactorial hq (fun n ↦ n ^ 2) (fun _ ↦ le_rfl)
    (norm_nonneg z) 0).congr fun n ↦ by
      simp [qGammaNat_succ, norm_div, norm_mul, norm_pow]).of_norm

end Convergence

/-! ### Classical derivatives at `0`, $q$-derivatives, and second-order equations -/

section Calculus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

private lemma hasDerivAt_quad_odd_zero {q : 𝕜} (hq : ‖q‖ < 1) (e : ℕ → ℕ) (he : ∀ n, n ^ 2 ≤ e n)
    (he0 : e 0 = 0) :
    HasDerivAt (oddQSeries q (fun n ↦ (-1 : 𝕜) ^ n * q ^ e n)) 1 0 := by
  simpa [he0] using hasDerivAt_oddQSeries_zero q (fun n ↦ (-1 : 𝕜) ^ n * q ^ e n) zero_lt_one
    ((summable_quad_pow_div_qFactorial hq e he zero_le_one 1).congr fun n ↦ by
      simp [norm_mul, norm_pow])

private lemma hasDerivAt_quad_even_zero {q : 𝕜} (hq : ‖q‖ < 1) (e : ℕ → ℕ)
    (he : ∀ n, n ^ 2 ≤ e n) :
    HasDerivAt (evenQSeries q (fun n ↦ (-1 : 𝕜) ^ n * q ^ e n)) 0 0 :=
  hasDerivAt_evenQSeries_zero q (fun n ↦ (-1 : 𝕜) ^ n * q ^ e n) zero_lt_one
    ((summable_quad_pow_div_qFactorial hq e he zero_le_one 0).congr fun n ↦ by
      simp [norm_mul, norm_pow])

/-- Classical derivative $(\sin_q)'(0) = 1$ for $\lVert q \rVert < 1$. -/
theorem hasDerivAt_qSin1_zero {q : 𝕜} (hq : ‖q‖ < 1) : HasDerivAt (qSin1 q) 1 0 := by
  have h1q : 0 < ‖1 - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by simp [← h] at hq)
  have hR : 0 < (2 * ‖1 - q‖)⁻¹ := by positivity
  simpa [qSin1_eq_oddQSeries] using hasDerivAt_oddQSeries_zero q (fun n ↦ (-1 : 𝕜) ^ n) hR
    ((summable_geom_pow_div_qFactorial hq hR.le
      (by rw [show (2 * ‖1 - q‖)⁻¹ * ‖1 - q‖ = 1 / 2 by field_simp]; norm_num) 1).congr
      fun n ↦ by simp)

/-- Classical derivative $(\cos_q)'(0) = 0$ for $\lVert q \rVert < 1$. -/
theorem hasDerivAt_qCos1_zero {q : 𝕜} (hq : ‖q‖ < 1) : HasDerivAt (qCos1 q) 0 0 := by
  have h1q : 0 < ‖1 - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by simp [← h] at hq)
  have hR : 0 < (2 * ‖1 - q‖)⁻¹ := by positivity
  simpa [qCos1_eq_evenQSeries] using hasDerivAt_evenQSeries_zero q (fun n ↦ (-1 : 𝕜) ^ n) hR
    ((summable_geom_pow_div_qFactorial hq hR.le
      (by rw [show (2 * ‖1 - q‖)⁻¹ * ‖1 - q‖ = 1 / 2 by field_simp]; norm_num) 0).congr
      fun n ↦ by simp)

/-- Classical derivative $(S_q)'(0) = 1$ for $\lVert q \rVert < 1$. -/
theorem hasDerivAt_qSin2_zero {q : 𝕜} (hq : ‖q‖ < 1) : HasDerivAt (qSin2 q) 1 0 :=
  hasDerivAt_quad_odd_zero hq (fun n ↦ 2 * n ^ 2 + n) (fun n ↦ by nlinarith) rfl

/-- Classical derivative $(C_q)'(0) = 0$ for $\lVert q \rVert < 1$. -/
theorem hasDerivAt_qCos2_zero {q : 𝕜} (hq : ‖q‖ < 1) : HasDerivAt (qCos2 q) 0 0 :=
  hasDerivAt_quad_even_zero hq (fun n ↦ 2 * n ^ 2 - n) sq_le_two_mul_sq_sub

/-- Classical derivative $\sin'(0; q) = 1$ for $\lVert q \rVert < 1$. -/
theorem hasDerivAt_qSin3_zero {q : 𝕜} (hq : ‖q‖ < 1) : HasDerivAt (qSin3 q) 1 0 := by
  rw [qSin3_eq_oddQSeries]
  exact hasDerivAt_quad_odd_zero hq (fun n ↦ n ^ 2 + n) (fun n ↦ Nat.le_add_right _ _) rfl

/-- Classical derivative $\cos'(0; q) = 0$ for $\lVert q \rVert < 1$. -/
theorem hasDerivAt_qCos3_zero {q : 𝕜} (hq : ‖q‖ < 1) : HasDerivAt (qCos3 q) 0 0 := by
  rw [qCos3_eq_evenQSeries]; exact hasDerivAt_quad_even_zero hq (fun n ↦ n ^ 2) (fun _ ↦ le_rfl)

/-- First-order $D_q$-derivative $D_q \sin_q z = \cos_q z$ for $\lVert q \rVert < 1$ and
$\lVert z \rVert \lVert 1 - q \rVert < 1$. -/
theorem qDeriv_qSin1 {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ * ‖1 - q‖ < 1) :
    qDeriv q (qSin1 q) z = qCos1 q z :=
  qDeriv_oddQSeries hq (summable_qSin1_term hq hz)
    (summable_qSin1_term hq (norm_mul_one_sub_lt_one hq hz))
    (by simpa [qSin1_eq_oddQSeries] using hasDerivAt_qSin1_zero hq)

/-- First-order $D_q$-derivative $D_q \cos_q z = -\sin_q z$ for $\lVert q \rVert < 1$ and
$\lVert z \rVert \lVert 1 - q \rVert < 1$. -/
theorem qDeriv_qCos1 {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ * ‖1 - q‖ < 1) :
    qDeriv q (qCos1 q) z = -qSin1 q z := by
  rw [qCos1_eq_evenQSeries, qDeriv_evenQSeries hq (summable_qCos1_term hq hz)
    (summable_qCos1_term hq (norm_mul_one_sub_lt_one hq hz)) (hasDerivAt_qCos1_zero hq),
    oddQSeries, qSin1_def, ← tsum_neg]
  exact tsum_congr fun n ↦ by rw [pow_succ]; ring

/-- Dual $D_{q^{-1}}$-derivative $D_{q^{-1}} \sin_q z = \cos_q(z / q)$ for $\lVert q \rVert < 1$,
$q \ne 0$, and $\lVert z / q \rVert \lVert 1 - q \rVert < 1$. -/
theorem qDerivInv_qSin1 {q z : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hz : ‖z / q‖ * ‖1 - q‖ < 1) :
    qDerivInv q (qSin1 q) z = qCos1 q (z / q) := by
  by_cases hz₀ : z = 0
  · subst hz₀; rw [qDerivInv_zero, (hasDerivAt_qSin1_zero hq).deriv, zero_div, qCos1_zero]
  · rw [qDerivInv_eq_qDeriv_div q _ hz₀ hq₀, qDeriv_qSin1 hq hz]

/-- Dual $D_{q^{-1}}$-derivative $D_{q^{-1}} \cos_q z = -\sin_q(z / q)$ for $\lVert q \rVert < 1$,
$q \ne 0$, and $\lVert z / q \rVert \lVert 1 - q \rVert < 1$. -/
theorem qDerivInv_qCos1 {q z : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hz : ‖z / q‖ * ‖1 - q‖ < 1) :
    qDerivInv q (qCos1 q) z = -qSin1 q (z / q) := by
  by_cases hz₀ : z = 0
  · subst hz₀; rw [qDerivInv_zero, (hasDerivAt_qCos1_zero hq).deriv, zero_div, qSin1_zero, neg_zero]
  · rw [qDerivInv_eq_qDeriv_div q _ hz₀ hq₀, qDeriv_qCos1 hq hz]

/-- Second-order $q$-difference equation $D_q^2 \sin_q z + \sin_q z = 0$ for $\lVert q \rVert < 1$
and $\lVert z \rVert \lVert 1 - q \rVert < 1$. -/
theorem qDeriv_qDeriv_qSin1 {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ * ‖1 - q‖ < 1) :
    qDeriv q (qDeriv q (qSin1 q)) z + qSin1 q z = 0 := by
  by_cases hz₀ : z = 0
  · subst hz₀
    have heq : qDeriv q (qSin1 q) =ᶠ[nhds 0] qCos1 q :=
      (eventually_norm_mul_one_sub_lt_one hq).mono fun _ ht ↦ qDeriv_qSin1 hq ht
    rw [qDeriv_zero, heq.deriv_eq, (hasDerivAt_qCos1_zero hq).deriv, qSin1_zero, add_zero]
  · rw [qDeriv_of_ne_zero hz₀, qDeriv_qSin1 hq hz,
      qDeriv_qSin1 hq (norm_mul_one_sub_lt_one hq hz),
      ← qDeriv_of_ne_zero (q := q) (f := qCos1 q) hz₀, qDeriv_qCos1 hq hz, neg_add_cancel]

/-- Second-order $q$-difference equation $D_q^2 \cos_q z + \cos_q z = 0$ for $\lVert q \rVert < 1$
and $\lVert z \rVert \lVert 1 - q \rVert < 1$. -/
theorem qDeriv_qDeriv_qCos1 {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ * ‖1 - q‖ < 1) :
    qDeriv q (qDeriv q (qCos1 q)) z + qCos1 q z = 0 := by
  by_cases hz₀ : z = 0
  · subst hz₀
    have heq : qDeriv q (qCos1 q) =ᶠ[nhds 0] (-qSin1 q) :=
      (eventually_norm_mul_one_sub_lt_one hq).mono fun _ ht ↦ qDeriv_qCos1 hq ht
    rw [qDeriv_zero, heq.deriv_eq, (hasDerivAt_qSin1_zero hq).neg.deriv, qCos1_zero, neg_add_cancel]
  · rw [qDeriv_of_ne_zero hz₀, qDeriv_qCos1 hq hz,
      qDeriv_qCos1 hq (norm_mul_one_sub_lt_one hq hz),
      ← qDeriv_of_ne_zero (q := q) (f := fun t ↦ -qSin1 q t) hz₀, qDeriv_neg q (qSin1 q) hz₀,
      qDeriv_qSin1 hq hz, neg_add_cancel]

/-- First-order $D_q$-derivative $D_q S_q z = C_q(qz)$ for $\lVert q \rVert < 1$. -/
theorem qDeriv_qSin2 {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    qDeriv q (qSin2 q) z = qCos2 q (q * z) := by
  rw [qSin2_eq_oddQSeries, qDeriv_oddQSeries hq (summable_qSin2_term hq z)
    (summable_qSin2_term hq (q * z))
    (by simpa [qSin2_eq_oddQSeries, zero_pow two_ne_zero] using hasDerivAt_qSin2_zero hq),
    evenQSeries, qCos2_def]
  refine tsum_congr fun n ↦ ?_
  have hle : n ≤ 2 * n ^ 2 := by nlinarith
  have hexp : 2 * n ^ 2 - n + 2 * n = 2 * n ^ 2 + n := by omega
  rw [mul_pow, ← hexp, pow_add]; ring

/-- First-order $D_q$-derivative $D_q C_q z = -S_q(qz)$ for $\lVert q \rVert < 1$. -/
theorem qDeriv_qCos2 {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    qDeriv q (qCos2 q) z = -qSin2 q (q * z) := by
  rw [qCos2_eq_evenQSeries, qDeriv_evenQSeries hq (summable_qCos2_term hq z)
    (summable_qCos2_term hq (q * z)) (hasDerivAt_qCos2_zero hq), oddQSeries, qSin2_def, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have h1 : 2 * (n + 1) ^ 2 = (2 * n ^ 2 + 3 * n + 1) + (n + 1) := by ring
  have hexp : 2 * (n + 1) ^ 2 - (n + 1) = (2 * n ^ 2 + n) + (2 * n + 1) := by omega
  rw [hexp, pow_add, pow_succ, mul_pow]; ring

/-- Dual $D_{q^{-1}}$-derivative $D_{q^{-1}} S_q z = C_q z$ for $\lVert q \rVert < 1$,
$q \ne 0$. -/
theorem qDerivInv_qSin2 {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (z : 𝕜) :
    qDerivInv q (qSin2 q) z = qCos2 q z := by
  by_cases hz₀ : z = 0
  · subst hz₀; rw [qDerivInv_zero, (hasDerivAt_qSin2_zero hq).deriv, qCos2_zero]
  · rw [qDerivInv_eq_qDeriv_div q _ hz₀ hq₀, qDeriv_qSin2 hq (z / q), mul_div_cancel₀ z hq₀]

/-- Dual $D_{q^{-1}}$-derivative $D_{q^{-1}} C_q z = -S_q z$ for $\lVert q \rVert < 1$,
$q \ne 0$. -/
theorem qDerivInv_qCos2 {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (z : 𝕜) :
    qDerivInv q (qCos2 q) z = -qSin2 q z := by
  by_cases hz₀ : z = 0
  · subst hz₀; rw [qDerivInv_zero, (hasDerivAt_qCos2_zero hq).deriv, qSin2_zero, neg_zero]
  · rw [qDerivInv_eq_qDeriv_div q _ hz₀ hq₀, qDeriv_qCos2 hq (z / q), mul_div_cancel₀ z hq₀]

/-- Second-order $q$-difference equation $D_{q^{-1}}^2 S_q z + S_q z = 0$. -/
theorem qDerivInv_qDerivInv_qSin2 {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (z : 𝕜) :
    qDerivInv q (qDerivInv q (qSin2 q)) z + qSin2 q z = 0 := by
  rw [show qDerivInv q (qSin2 q) = qCos2 q from funext (qDerivInv_qSin2 hq hq₀),
    qDerivInv_qCos2 hq hq₀ z, neg_add_cancel]

/-- Second-order $q$-difference equation $D_{q^{-1}}^2 C_q z + C_q z = 0$. -/
theorem qDerivInv_qDerivInv_qCos2 {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (z : 𝕜) :
    qDerivInv q (qDerivInv q (qCos2 q)) z + qCos2 q z = 0 := by
  rw [show qDerivInv q (qCos2 q) = fun t ↦ -qSin2 q t from funext (qDerivInv_qCos2 hq hq₀)]
  by_cases hz₀ : z = 0
  · subst hz₀; rw [qDerivInv_zero]
    change deriv (-qSin2 q) 0 + qCos2 q 0 = 0
    rw [(hasDerivAt_qSin2_zero hq).neg.deriv, qCos2_zero, neg_add_cancel]
  · rw [qDerivInv_neg q (qSin2 q) hz₀, qDerivInv_qSin2 hq hq₀ z, neg_add_cancel]

private lemma qDeriv_qSin3_eq_evenQSeries {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    qDeriv q (qSin3 q) z = evenQSeries q (fun n ↦ (-1 : 𝕜) ^ n * q ^ (n ^ 2 + n)) z := by
  rw [qSin3_eq_oddQSeries]
  exact qDeriv_oddQSeries hq
    ((summable_qSin3_term hq z).congr fun n ↦ by rw [qGammaNat_succ])
    ((summable_qSin3_term hq (q * z)).congr fun n ↦ by rw [qGammaNat_succ])
    (by simpa [qSin3_eq_oddQSeries, zero_pow two_ne_zero] using hasDerivAt_qSin3_zero hq)

private lemma qDeriv_qCos3_eq_oddQSeries {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    qDeriv q (qCos3 q) z = oddQSeries q (fun n ↦ (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) ^ 2)) z := by
  rw [qCos3_eq_evenQSeries]
  exact qDeriv_evenQSeries hq
    ((summable_qCos3_term hq z).congr fun n ↦ by rw [qGammaNat_succ])
    ((summable_qCos3_term hq (q * z)).congr fun n ↦ by rw [qGammaNat_succ])
    (by simpa [qCos3_eq_evenQSeries] using hasDerivAt_qCos3_zero hq)

/-- First-order $D_q$-derivative $D_q \sin(z; q) = \cos(s z; q)$ whenever $s^2 = q$. -/
theorem qDeriv_qSin3 {q s : 𝕜} (hq : ‖q‖ < 1) (hs : s ^ 2 = q) (z : 𝕜) :
    qDeriv q (qSin3 q) z = qCos3 q (s * z) := by
  rw [qDeriv_qSin3_eq_evenQSeries hq z, evenQSeries, qCos3_def]
  exact tsum_congr fun n ↦ by rw [qGammaNat_succ, mul_pow, pow_mul s 2 n, hs, pow_add]; ring

/-- First-order $D_q$-derivative $D_q \cos(z; q) = -s \sin(s z; q)$ whenever $s^2 = q$. -/
theorem qDeriv_qCos3 {q s : 𝕜} (hq : ‖q‖ < 1) (hs : s ^ 2 = q) (z : 𝕜) :
    qDeriv q (qCos3 q) z = -s * qSin3 q (s * z) := by
  rw [qDeriv_qCos3_eq_oddQSeries hq z, oddQSeries, qSin3_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [qGammaNat_succ, mul_pow, pow_succ s (2 * n), pow_mul s 2 n, hs,
    show (n + 1) ^ 2 = (n ^ 2 + n) + n + 1 by ring, pow_succ q, pow_add q (n ^ 2 + n) n,
    pow_succ (-1 : 𝕜) n, ← hs]
  ring

/-- Dual $D_{q^{-1}}$-derivative $D_{q^{-1}} \sin(z; q) = \cos(s^{-1} z; q)$ whenever $s^2 = q$. -/
theorem qDerivInv_qSin3 {q s : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hs : s ^ 2 = q) (z : 𝕜) :
    qDerivInv q (qSin3 q) z = qCos3 q (s⁻¹ * z) := by
  by_cases hz₀ : z = 0
  · subst hz₀; rw [qDerivInv_zero, (hasDerivAt_qSin3_zero hq).deriv, mul_zero, qCos3_zero]
  · have hs₀ : s ≠ 0 := fun h ↦ hq₀ (by rw [← hs, h]; simp)
    rw [qDerivInv_eq_qDeriv_div q _ hz₀ hq₀, qDeriv_qSin3 hq hs (z / q),
      show s * (z / q) = s⁻¹ * z by rw [← hs]; field_simp [hs₀]]

/-- Dual $D_{q^{-1}}$-derivative $D_{q^{-1}} \cos(z; q) = -s \sin(s^{-1} z; q)$ whenever
$s^2 = q$. -/
theorem qDerivInv_qCos3 {q s : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hs : s ^ 2 = q) (z : 𝕜) :
    qDerivInv q (qCos3 q) z = -s * qSin3 q (s⁻¹ * z) := by
  by_cases hz₀ : z = 0
  · subst hz₀; rw [qDerivInv_zero, (hasDerivAt_qCos3_zero hq).deriv, mul_zero, qSin3_zero, mul_zero]
  · have hs₀ : s ≠ 0 := fun h ↦ hq₀ (by rw [← hs, h]; simp)
    rw [qDerivInv_eq_qDeriv_div q _ hz₀ hq₀, qDeriv_qCos3 hq hs (z / q),
      show s * (z / q) = s⁻¹ * z by rw [← hs]; field_simp [hs₀]]

/-- Square-root-free second-order $q$-difference equation
$q^{-1} D_{q^{-1}} D_q \sin(z; q) + \sin(z; q) = 0$ for $\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem qDiff_qSin3 {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (z : 𝕜) :
    q⁻¹ * qDerivInv q (qDeriv q (qSin3 q)) z + qSin3 q z = 0 := by
  have hd0 := hasDerivAt_quad_even_zero hq (fun n ↦ n ^ 2 + n) (fun n ↦ Nat.le_add_right _ _)
  rw [show qDeriv q (qSin3 q) = evenQSeries q (fun n ↦ (-1 : 𝕜) ^ n * q ^ (n ^ 2 + n)) from
    funext (qDeriv_qSin3_eq_evenQSeries hq)]
  by_cases hz₀ : z = 0
  · subst hz₀; rw [qDerivInv_zero, hd0.deriv, mul_zero, qSin3_zero, add_zero]
  · have hs_ev : ∀ w : 𝕜, Summable fun n : ℕ ↦
        ((-1 : 𝕜) ^ n * q ^ (n ^ 2 + n)) * w ^ (2 * n) / QAnalogue.qFactorial q (2 * n) := fun w ↦
      ((summable_quad_pow_div_qFactorial hq (fun n ↦ n ^ 2 + n) (fun n ↦ Nat.le_add_right _ _)
        (norm_nonneg w) 0).congr fun n ↦ by simp [norm_div, norm_mul, norm_pow]).of_norm
    rw [qDerivInv_eq_qDeriv_div q _ hz₀ hq₀,
      qDeriv_evenQSeries hq (hs_ev (z / q)) (hs_ev (q * (z / q))) hd0,
      oddQSeries, qSin3_def, ← tsum_mul_left, add_eq_zero_iff_eq_neg, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [qGammaNat_succ, div_pow, pow_succ (-1 : 𝕜) n,
      show (n + 1) ^ 2 + (n + 1) = (n ^ 2 + n) + (2 * n + 1) + 1 by ring,
      pow_add, pow_add, pow_one]
    field_simp [hq₀]

/-- Square-root-free second-order $q$-difference equation
$q^{-1} D_{q^{-1}} D_q \cos(z; q) + \cos(z; q) = 0$ for $\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem qDiff_qCos3 {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (z : 𝕜) :
    q⁻¹ * qDerivInv q (qDeriv q (qCos3 q)) z + qCos3 q z = 0 := by
  have hsq : ∀ n : ℕ, n ^ 2 ≤ (n + 1) ^ 2 := fun n ↦ Nat.pow_le_pow_left (Nat.le_succ n) 2
  have hd0 : HasDerivAt (oddQSeries q (fun n ↦ (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) ^ 2)))
      ((-1 : 𝕜) ^ (0 + 1) * q ^ ((0 + 1) ^ 2)) 0 :=
    hasDerivAt_oddQSeries_zero q (fun n ↦ (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) ^ 2)) zero_lt_one
      ((summable_quad_pow_div_qFactorial hq (fun n ↦ (n + 1) ^ 2) hsq
        zero_le_one 1).congr fun n ↦ by simp [norm_mul, norm_pow])
  rw [show qDeriv q (qCos3 q) =
      oddQSeries q (fun n ↦ (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) ^ 2)) from
    funext (qDeriv_qCos3_eq_oddQSeries hq)]
  by_cases hz₀ : z = 0
  · subst hz₀; rw [qDerivInv_zero, hd0.deriv, qCos3_zero]; simp; field_simp [hq₀]; ring
  · have hs_odd : ∀ w : 𝕜, Summable fun n : ℕ ↦
        ((-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) ^ 2)) * w ^ (2 * n + 1) /
          QAnalogue.qFactorial q (2 * n + 1) := fun w ↦
      ((summable_quad_pow_div_qFactorial hq (fun n ↦ (n + 1) ^ 2) hsq
        (norm_nonneg w) 1).congr fun n ↦ by simp [norm_div, norm_mul, norm_pow]).of_norm
    rw [qDerivInv_eq_qDeriv_div q _ hz₀ hq₀,
      qDeriv_oddQSeries hq (hs_odd (z / q)) (hs_odd (q * (z / q))) hd0,
      evenQSeries, qCos3_def, ← tsum_mul_left, add_eq_zero_iff_eq_neg, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [qGammaNat_succ, div_pow, pow_succ (-1 : 𝕜) n,
      show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, pow_add, pow_add, pow_one]
    field_simp [hq₀]

/-- `QCalculus.qSin3` solves the Type I equation $q^{-1} D_{q^{-1}} D_q y + y = 0$ on `I`. -/
theorem isQDiffSolutionI_qSin3 {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (I : Set 𝕜) :
    IsQDiffSolutionI q (fun _ ↦ 0) (fun _ ↦ 1) (qSin3 q) I :=
  fun x _ ↦ by simpa using qDiff_qSin3 hq hq₀ x

/-- `QCalculus.qCos3` solves the Type I equation $q^{-1} D_{q^{-1}} D_q y + y = 0$ on `I`. -/
theorem isQDiffSolutionI_qCos3 {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (I : Set 𝕜) :
    IsQDiffSolutionI q (fun _ ↦ 0) (fun _ ↦ 1) (qCos3 q) I :=
  fun x _ ↦ by simpa using qDiff_qCos3 hq hq₀ x

/-- `QCalculus.qSin3` solves the Type II equation $q^{-1} D_{q^{-1}} D_q y + y = 0$ on `I`. -/
theorem isQDiffSolutionII_qSin3 {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (I : Set 𝕜) :
    IsQDiffSolutionII q (fun _ ↦ 0) (fun _ ↦ 1) (qSin3 q) I :=
  fun x _ ↦ by simpa using qDiff_qSin3 hq hq₀ x

/-- `QCalculus.qCos3` solves the Type II equation $q^{-1} D_{q^{-1}} D_q y + y = 0$ on `I`. -/
theorem isQDiffSolutionII_qCos3 {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (I : Set 𝕜) :
    IsQDiffSolutionII q (fun _ ↦ 0) (fun _ ↦ 1) (qCos3 q) I :=
  fun x _ ↦ by simpa using qDiff_qCos3 hq hq₀ x

end Calculus

/-! ### Real specializations of the third $q$-trigonometric pair -/

section RealSpecialization

/-- Real specialization of `QCalculus.qDeriv_qSin3` with $s = \sqrt{q}$ for $0 < q < 1$. -/
theorem qDeriv_qSin3_real {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (x : ℝ) :
    qDeriv q (qSin3 q) x = qCos3 q (Real.sqrt q * x) :=
  qDeriv_qSin3 (by rw [Real.norm_eq_abs, abs_of_pos hq₀]; exact hq₁) (Real.sq_sqrt hq₀.le) x

/-- Real specialization of `QCalculus.qDeriv_qCos3` with $s = \sqrt{q}$ for $0 < q < 1$. -/
theorem qDeriv_qCos3_real {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (x : ℝ) :
    qDeriv q (qCos3 q) x = -Real.sqrt q * qSin3 q (Real.sqrt q * x) :=
  qDeriv_qCos3 (by rw [Real.norm_eq_abs, abs_of_pos hq₀]; exact hq₁) (Real.sq_sqrt hq₀.le) x

/-- Real specialization of `QCalculus.qDerivInv_qSin3` with $s = \sqrt{q}$ for $0 < q < 1$. -/
theorem qDerivInv_qSin3_real {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (x : ℝ) :
    qDerivInv q (qSin3 q) x = qCos3 q ((Real.sqrt q)⁻¹ * x) :=
  qDerivInv_qSin3 (by rw [Real.norm_eq_abs, abs_of_pos hq₀]; exact hq₁) hq₀.ne'
    (Real.sq_sqrt hq₀.le) x

/-- Real specialization of `QCalculus.qDerivInv_qCos3` with $s = \sqrt{q}$ for $0 < q < 1$. -/
theorem qDerivInv_qCos3_real {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (x : ℝ) :
    qDerivInv q (qCos3 q) x = -Real.sqrt q * qSin3 q ((Real.sqrt q)⁻¹ * x) :=
  qDerivInv_qCos3 (by rw [Real.norm_eq_abs, abs_of_pos hq₀]; exact hq₁) hq₀.ne'
    (Real.sq_sqrt hq₀.le) x

end RealSpecialization

/-! ### Half-integer Jackson $q$-Bessel representations -/

section HalfIntegerQBessel

private lemma qPochhammer_two_mul (q : ℝ) (n : ℕ) :
    TauCeti.qPochhammer q q (2 * n) =
      TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ, ih, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      ← pow_mul, pow_succ', pow_add, pow_one]; ring

private lemma odd_bessel_bridge {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hx : 0 < x)
    (c : ℕ → ℝ) :
    (∑' n : ℕ, c n * x ^ (2 * n + 1) / QAnalogue.qFactorial q (2 * n + 1)) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        Real.sqrt (x * (1 - q)) *
        ((TauCeti.qPochhammerInf ((q ^ 2) ^ ((1 / 2 : ℝ) + 1)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
          ∑' n : ℕ, c n /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
              TauCeti.qPochhammer ((q ^ 2) ^ ((1 / 2 : ℝ) + 1)) (q ^ 2) n) *
            (x * (1 - q)) ^ ((2 * n : ℝ) + 1 / 2)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hq2n : ‖q ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hq₀)]; nlinarith
  have hp2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2n hq2n
  have hp3 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2n
    (by rw [Real.norm_eq_abs, abs_of_pos (pow_pos hq₀ 3)]; nlinarith [sq_pos_of_pos hq₀])
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq2n q
  rw [show q * q ^ 2 = q ^ 3 by ring] at hshift
  rw [show (q ^ 2) ^ ((1 / 2 : ℝ) + 1) = q ^ 3 by
      rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq₀.le]; norm_num,
    mul_right_comm _ (Real.sqrt (x * (1 - q))), ← mul_assoc _ _ (∑' _, _),
    show (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        (TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) =
      (1 - q)⁻¹ by rw [hshift]; field_simp [hp2, hp3, h1q.ne'],
    mul_right_comm (1 - q)⁻¹, mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h := qPochhammer_self_eq_one_sub_pow_mul_qFactorial q (2 * n + 1)
  have h1 := TauCeti.qPochhammer_succ q (q ^ 2) n
  have h2 := TauCeti.qPochhammer_succ_left q (q ^ 2) n
  rw [show q * q ^ 2 = q ^ 3 by ring] at h2
  rw [TauCeti.qPochhammer_succ, qPochhammer_two_mul, pow_succ (1 - q)] at h
  rw [← pow_mul] at h1
  rw [show QAnalogue.qFactorial q (2 * n + 1) =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer (q ^ 3) (q ^ 2) n /
          (1 - q) ^ (2 * n) from
      (eq_div_iff (pow_ne_zero (2 * n) h1q.ne')).mpr (mul_left_cancel₀ h1q.ne'
        (by linear_combination -h + TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * (h2 - h1))),
    mul_left_comm (Real.sqrt (x * (1 - q))), Real.sqrt_eq_rpow,
    ← Real.rpow_add (mul_pos hx h1q),
    show (1 / 2 : ℝ) + (2 * (n : ℝ) + 1 / 2) = ((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, mul_pow, pow_succ (1 - q)]
  field_simp [h1q.ne']

private lemma even_bessel_bridge {q x s : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hx : 0 < x)
    (hs : 0 < s) (c : ℕ → ℝ) :
    (∑' n : ℕ, c n * (x * s) ^ (2 * n) / QAnalogue.qFactorial q (2 * n)) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        Real.sqrt (x * (1 - q) * s) *
        ((TauCeti.qPochhammerInf ((q ^ 2) ^ (-(1 / 2 : ℝ) + 1)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
          ∑' n : ℕ, c n /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
              TauCeti.qPochhammer ((q ^ 2) ^ (-(1 / 2 : ℝ) + 1)) (q ^ 2) n) *
            (x * (1 - q) * s) ^ ((2 * n : ℝ) + -(1 / 2 : ℝ))) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hq2n : ‖q ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hq₀)]; nlinarith
  have hp2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2n hq2n
  have hp1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2n
    (by rw [Real.norm_eq_abs, abs_of_pos hq₀]; exact hq₁)
  rw [show (q ^ 2) ^ (-(1 / 2 : ℝ) + 1) = q by
      rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq₀.le]; norm_num,
    mul_right_comm _ (Real.sqrt (x * (1 - q) * s)), ← mul_assoc _ _ (∑' _, _),
    show (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        (TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) = 1 by
      field_simp [hp2, hp1],
    one_mul, mul_comm _ (Real.sqrt (x * (1 - q) * s)), ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h := qPochhammer_self_eq_one_sub_pow_mul_qFactorial q (2 * n)
  rw [qPochhammer_two_mul] at h
  rw [show QAnalogue.qFactorial q (2 * n) =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n /
          (1 - q) ^ (2 * n) from
      (eq_div_iff (pow_ne_zero (2 * n) h1q.ne')).mpr (by linear_combination -h),
    mul_left_comm (Real.sqrt (x * (1 - q) * s)), Real.sqrt_eq_rpow,
    ← Real.rpow_add (mul_pos (mul_pos hx h1q) hs),
    show (1 / 2 : ℝ) + (2 * (n : ℝ) + -(1 / 2)) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, mul_pow, mul_pow, mul_pow]
  field_simp [h1q.ne']

private lemma sq_pow_choose_add (q : ℝ) (n : ℕ) :
    (q ^ 2) ^ (n.choose 2 + n) = q ^ (n ^ 2 + n) := by
  rw [← pow_mul]; congr 1
  rw [Nat.choose_two_right, mul_add, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  cases n with | zero => rfl | succ m => simp only [Nat.add_sub_cancel]; ring

/-- Half-integer Jackson $q$-Bessel representation of $\sin_q(x)$ for $0 < q < 1$ and $0 < x$. -/
theorem qSin1_eq_jacksonQBessel1 {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hx : 0 < x) :
    qSin1 q x =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        Real.sqrt (x * (1 - q)) * jacksonQBessel1 (1 / 2) (q ^ 2) (2 * x * (1 - q)) := by
  rw [qSin1_def, jacksonQBessel1_def, odd_bessel_bridge hq₀ hq₁ hx (fun n ↦ (-1 : ℝ) ^ n)]
  congr 2; exact tsum_congr fun n ↦ by rw [show 2 * x * (1 - q) / 2 = x * (1 - q) by ring]

/-- Half-integer Jackson $q$-Bessel representation of $\cos_q(x)$ for $0 < q < 1$ and $0 < x$. -/
theorem qCos1_eq_jacksonQBessel1 {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hx : 0 < x) :
    qCos1 q x =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        Real.sqrt (x * (1 - q)) * jacksonQBessel1 (-(1 / 2)) (q ^ 2) (2 * x * (1 - q)) := by
  have h := even_bessel_bridge hq₀ hq₁ hx zero_lt_one (fun n ↦ (-1 : ℝ) ^ n)
  simp only [mul_one] at h; rw [qCos1_def, jacksonQBessel1_def, h]
  congr 2; exact tsum_congr fun n ↦ by rw [show 2 * x * (1 - q) / 2 = x * (1 - q) by ring]

/-- Half-integer Jackson $q$-Bessel representation of $S_q(x)$ for $0 < q < 1$ and $0 < x$. -/
theorem qSin2_eq_jacksonQBessel2 {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hx : 0 < x) :
    qSin2 q x =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        Real.sqrt (x * (1 - q)) * jacksonQBessel2 (1 / 2) (q ^ 2) (2 * x * (1 - q)) := by
  rw [qSin2_def, jacksonQBessel2_def,
    odd_bessel_bridge hq₀ hq₁ hx (fun n ↦ (-1 : ℝ) ^ n * q ^ (2 * n ^ 2 + n))]
  congr 2; refine tsum_congr fun n ↦ ?_
  rw [show (q ^ 2) ^ ((n : ℝ) * ((n : ℝ) + 1 / 2)) = q ^ (2 * n ^ 2 + n) by
      rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq₀.le,
        show (2 : ℕ) * ((n : ℝ) * ((n : ℝ) + 1 / 2)) = ((2 * n ^ 2 + n : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_natCast],
    show 2 * x * (1 - q) / 2 = x * (1 - q) by ring]

/-- Half-integer Jackson $q$-Bessel representation of $C_q(x)$ for $0 < q < 1$ and $0 < x$. -/
theorem qCos2_eq_jacksonQBessel2 {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hx : 0 < x) :
    qCos2 q x =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        Real.sqrt (x * (1 - q)) * jacksonQBessel2 (-(1 / 2)) (q ^ 2) (2 * x * (1 - q)) := by
  have h := even_bessel_bridge hq₀ hq₁ hx zero_lt_one
    (fun n ↦ (-1 : ℝ) ^ n * q ^ (2 * n ^ 2 - n))
  simp only [mul_one] at h; rw [qCos2_def, jacksonQBessel2_def, h]
  congr 2; refine tsum_congr fun n ↦ ?_
  have hle : n ≤ 2 * n ^ 2 := by nlinarith
  rw [show (q ^ 2) ^ ((n : ℝ) * ((n : ℝ) + -(1 / 2 : ℝ))) = q ^ (2 * n ^ 2 - n) by
      rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq₀.le,
        show (2 : ℕ) * ((n : ℝ) * (n + -(1 / 2 : ℝ))) = ((2 * n ^ 2 - n : ℕ) : ℝ) by
          rw [Nat.cast_sub hle]; push_cast; ring, Real.rpow_natCast],
    show 2 * x * (1 - q) / 2 = x * (1 - q) by ring]

/-- Half-integer Jackson $q$-Bessel representation of $\sin(x; q)$ for $0 < q < 1$ and $0 < x$. -/
theorem qSin3_eq_jacksonQBessel3 {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hx : 0 < x) :
    qSin3 q x =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        Real.sqrt (x * (1 - q)) * jacksonQBessel3 (1 / 2) (q ^ 2) (x * (1 - q)) := by
  rw [qSin3_def, jacksonQBessel3_def, tsum_congr fun n ↦ by rw [qGammaNat_succ],
    odd_bessel_bridge hq₀ hq₁ hx (fun n ↦ (-1 : ℝ) ^ n * q ^ (n ^ 2 + n))]
  congr 2; exact tsum_congr fun n ↦ by rw [sq_pow_choose_add]

/-- Half-integer Jackson $q$-Bessel representation of $\cos(x; q)$ for $0 < q < 1$ and $0 < x$. -/
theorem qCos3_eq_jacksonQBessel3 {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hx : 0 < x) :
    qCos3 q x =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        Real.sqrt (x * (1 - q) * q ^ (-(1 / 2 : ℝ))) *
        jacksonQBessel3 (-(1 / 2)) (q ^ 2) (x * (1 - q) * q ^ (-(1 / 2 : ℝ))) := by
  rw [qCos3_def, jacksonQBessel3_def]
  have h := even_bessel_bridge hq₀ hq₁ hx (Real.rpow_pos_of_pos hq₀ (-(1 / 2 : ℝ)))
    (fun n ↦ (-1 : ℝ) ^ n * q ^ (n ^ 2 + n))
  rw [tsum_congr fun n ↦ ?_, h]
  · congr 2; exact tsum_congr fun n ↦ by rw [sq_pow_choose_add]
  · rw [qGammaNat_succ, mul_pow, ← Real.rpow_natCast (q ^ (-(1 / 2 : ℝ))) (2 * n),
      ← Real.rpow_mul hq₀.le, show -(1 / 2 : ℝ) * ((2 * n : ℕ) : ℝ) = -(n : ℝ) by
        push_cast; ring, Real.rpow_neg hq₀.le, Real.rpow_natCast, pow_add]
    field_simp [hq₀.ne']

end HalfIntegerQBessel

end QCalculus
