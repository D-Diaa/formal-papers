module

public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.Analysis.QCalculus.Summation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The Rogers--Fine Identity and Andrews's Partial-Theta Transformation

Classical $q$-series transformations over fields and complete normed fields built on
`TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `QCalculus.phi21`, `QCalculus.phi32`,
and `QCalculus.tsum_andrewsSubbaraoVidyasagar`. All proofs use standard Lean axioms.

## Main declarations

* `QCalculus.summable_norm_phi32_term`, `QCalculus.summable_phi32_term`.
* `QCalculus.rogersFine_step`, `QCalculus.rogersFine_iter`,
  `QCalculus.summable_norm_rogersFine_rhs`, `QCalculus.hasSum_rogersFine`,
  `QCalculus.tsum_rogersFine`.
* `QCalculus.sum_qPochhammer_mul_inv_eq`, `QCalculus.andrews_partialTheta_transform_core`,
  `QCalculus.andrews_partialTheta_transform`, `QCalculus.andrews_partialTheta_transform_neg_one`.
* `QCalculus.tsum_rogersFine_witness`, `QCalculus.andrews_partialTheta_witness`,
  `QCalculus.not_summable_rogersFine_at_one`.
-/

public section

namespace QCalculus

open TauCeti (qPochhammer qPochhammerInf)

section Helpers

private def antidiagEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv p := by
    rcases p with ⟨n, ⟨k, hk⟩⟩
    have hs : k + (n - k) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ hk)
    exact Sigma.ext hs ((Fin.heq_ext_iff (congrArg (· + 1) hs)).mpr rfl)
  right_inv p := by rcases p with ⟨k, m⟩; exact Prod.ext rfl (Nat.add_sub_cancel_left k m)

private lemma summable_sum_range_of_summable_prod (f : ℕ → ℕ → ℝ)
    (hf : Summable fun p : ℕ × ℕ ↦ f p.1 p.2) :
    Summable fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), f k (n - k) :=
  (antidiagEquiv.summable_iff.mpr hf).sigma.congr fun n ↦ by
    dsimp only [Function.comp_apply, antidiagEquiv, Equiv.coe_fn_mk]
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun k ↦ f k (n - k))]

private lemma tsum_sum_range_eq_tsum_prod {G : Type*} [NormedAddCommGroup G]
    (f : ℕ → ℕ → G) (hf : Summable fun p : ℕ × ℕ ↦ f p.1 p.2) :
    (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), f k (n - k)) = ∑' p : ℕ × ℕ, f p.1 p.2 :=
  (tsum_congr fun n ↦ (Fin.sum_univ_eq_sum_range (fun k ↦ f k (n - k)) (n + 1)).symm.trans
    (tsum_fintype (fun k : Fin (n + 1) ↦ f k.1 (n - k.1))).symm).trans
    (((antidiagEquiv.summable_iff.mpr hf).tsum_sigma' (fun _ ↦ Summable.of_finite)).symm.trans
      (antidiagEquiv.tsum_eq fun p : ℕ × ℕ ↦ f p.1 p.2))

private lemma sum_range_sum_range_sub {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1), f j (k - j)) =
      ∑ j ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N - j + 1), f j s := by
  rw [show (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1), f j (k - j)) =
      ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), if j ≤ k then f j (k - j) else 0
    from Finset.sum_congr rfl fun k hk ↦ by
      have := Finset.mem_range.mp hk; rw [← Finset.sum_filter, show Finset.filter
        (fun j ↦ j ≤ k) (Finset.range (N + 1)) = Finset.range (k + 1) from by ext j; simp; omega],
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; have := Finset.mem_range.mp hj
  rw [← Finset.sum_filter, show Finset.filter (fun k ↦ j ≤ k) (Finset.range (N + 1)) =
      Finset.Ico j (N + 1) from by ext k; simp; omega, Finset.sum_Ico_eq_sum_range,
    show N + 1 - j = N - j + 1 by omega]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Nat.add_sub_cancel_left]

private lemma qPochhammer_ne_zero_of_le' {K : Type*} [Field K] {a q : K} {m n : ℕ}
    (hmn : m ≤ n) (hn : qPochhammer a q n ≠ 0) : qPochhammer a q m ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact left_ne_zero_of_mul (TauCeti.qPochhammer_add a q m r ▸ hn)

private lemma qPochhammer_ne_zero_of_forall {K : Type*} [Field K] {a q : K}
    (h : ∀ k : ℕ, a * q ^ k ≠ 1) (n : ℕ) : qPochhammer a q n ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ h k

private lemma qPochhammer_of_inf_ne_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {c q : 𝕜} (hq : ‖q‖ < 1) (hc : qPochhammerInf c q ≠ 0) (n : ℕ) : qPochhammer c q n ≠ 0 :=
  left_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c n ▸ hc)

private lemma qPochhammerInf_shift_ne_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {c q : 𝕜} (hq : ‖q‖ < 1) (hc : qPochhammerInf c q ≠ 0) (n : ℕ) :
    qPochhammerInf (c * q ^ n) q ≠ 0 :=
  right_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c n ▸ hc)

private lemma norm_mul_pow_le' {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜)
    (n : ℕ) : ‖a * q ^ n‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (by positivity) hq.le)

private lemma norm_mul_pow_lt_one' {𝕜 : Type*} [NormedField 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1)
    (hz : ‖z‖ < 1) (n : ℕ) : ‖z * q ^ n‖ < 1 := (norm_mul_pow_le' hq z n).trans_lt hz

private lemma mul_pow_ne_one_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {a q : 𝕜}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (k : ℕ) : a * q ^ k ≠ 1 := fun hk ↦
  lt_irrefl 1 (by simpa [hk] using norm_mul_pow_lt_one' hq ha k)

private lemma norm_qPochhammer_mul_pow_le_exp {𝕜 : Type*} [NormedField 𝕜] {a q : 𝕜}
    (hq : ‖q‖ < 1) (N n : ℕ) : ‖qPochhammer (a * q ^ N) q n‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) :=
  (norm_qPochhammer_le_exp (a * q ^ N) hq n).trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (norm_mul_pow_le' hq a N) (sub_pos.mpr hq).le))

private lemma norm_inv_qPochhammer_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {c q : 𝕜}
    (hq : ‖q‖ < 1) (hc : ∀ k : ℕ, c * q ^ k ≠ 1) (n : ℕ) :
    ‖(qPochhammer c q n)⁻¹‖ ≤ (1 + ‖c‖) * Real.exp (‖c‖ / (1 - ‖q‖)) / ‖qPochhammerInf c q‖ := by
  have hc_inf := TauCeti.qPochhammerInf_ne_zero hq hc
  rw [← show qPochhammerInf (c * q ^ n) q / qPochhammerInf c q = (qPochhammer c q n)⁻¹ by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c n]
      field_simp [qPochhammer_of_inf_ne_zero hq hc_inf n,
        qPochhammerInf_shift_ne_zero hq hc_inf n], norm_div]
  exact div_le_div_of_nonneg_right ((TauCeti.norm_qPochhammerInf_le hq (c * q ^ n)).trans
    (mul_le_mul ((norm_sub_le (1 : 𝕜) _).trans (by
      rw [norm_one]; linarith [norm_mul_pow_le' hq c n])) (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans
        (norm_mul_pow_le' hq c n)) (sub_pos.mpr hq).le)) (Real.exp_nonneg _) (by positivity)))
    (norm_nonneg _)

private lemma norm_inv_qPochhammer_shift_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {b q : 𝕜} (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, b * q ^ k ≠ 1) (N n : ℕ)
    (hinf : (1 / 2 : ℝ) ≤ ‖qPochhammerInf (b * q ^ N) q‖) :
    ‖(qPochhammer (b * q ^ N) q n)⁻¹‖ ≤ 2 * (1 + ‖b‖) * Real.exp (‖b‖ / (1 - ‖q‖)) := by
  have hnum : (1 + ‖b * q ^ N‖) * Real.exp (‖b * q ^ N‖ / (1 - ‖q‖)) ≤
      (1 + ‖b‖) * Real.exp (‖b‖ / (1 - ‖q‖)) := mul_le_mul
    (by linarith [norm_mul_pow_le' hq b N]) (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (norm_mul_pow_le' hq b N) (sub_pos.mpr hq).le)) (Real.exp_nonneg _) (by positivity)
  exact (norm_inv_qPochhammer_le hq (fun k ↦ by rw [mul_assoc, ← pow_add]; exact hb (N + k))
    n).trans ((div_le_div₀ (by positivity) hnum (by norm_num) hinf).trans_eq (by ring))

private lemma summable_norm_two_qPochhammer_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a₁ a₂ : 𝕜) {b₁ b₂ q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hb₁ : ∀ k : ℕ, b₁ * q ^ k ≠ 1) (hb₂ : ∀ k : ℕ, b₂ * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦ ‖qPochhammer a₁ q n * qPochhammer a₂ q n /
        (qPochhammer b₁ q n * qPochhammer b₂ q n) * z ^ n‖ := by
  let C := Real.exp (‖a₁‖ / (1 - ‖q‖)) * Real.exp (‖a₂‖ / (1 - ‖q‖)) *
    (((1 + ‖b₁‖) * Real.exp (‖b₁‖ / (1 - ‖q‖)) / ‖qPochhammerInf b₁ q‖) *
      ((1 + ‖b₂‖) * Real.exp (‖b₂‖ / (1 - ‖q‖)) / ‖qPochhammerInf b₂ q‖))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C)
  have := norm_qPochhammer_le_exp a₁ hq n; have := norm_qPochhammer_le_exp a₂ hq n
  have := norm_inv_qPochhammer_le hq hb₁ n; have := norm_inv_qPochhammer_le hq hb₂ n
  rw [norm_mul, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]; dsimp only [C]
  gcongr

private lemma summable_norm_one_qPochhammer_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {b q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦ ‖qPochhammer a q n / qPochhammer b q n * z ^ n‖ :=
  (summable_norm_two_qPochhammer_mul_pow a (0 : 𝕜) (b₂ := 0) hq hz hb (by simp)).congr
    fun n ↦ by simp only [TauCeti.qPochhammer_zero_left, mul_one]

private lemma summable_uncurry_mul_qPow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {f g : ℕ → 𝕜} {q : 𝕜} (hq : ‖q‖ < 1) (hf : Summable fun n ↦ ‖f n‖)
    (hg : Summable fun m ↦ ‖g m‖) :
    Summable (Function.uncurry fun n m : ℕ ↦ f n * g m * q ^ (n * m)) := by
  refine Summable.of_norm_bounded (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)) fun p ↦ ?_
  dsimp only [Function.uncurry]; rw [norm_mul, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)

end Helpers

/-! ### Private Heine-third helper for Andrews's partial-theta transformation -/

section HeineTransforms

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma sum_qBinom_qPochhammer_mul {R : Type*} [CommRing R] (u v q : R) (M : ℕ) :
    (∑ r ∈ Finset.range (M + 1),
        QAnalogue.qBinom q M r * qPochhammer u q (M - r) * qPochhammer v q r * u ^ r) =
      qPochhammer (u * v) q M := by
  induction M with
  | zero => simp
  | succ M ih =>
    let f (k r : ℕ) :=
      QAnalogue.qBinom q k r * qPochhammer u q (k - r) * qPochhammer v q r * u ^ r
    have hsplit : (∑ r ∈ Finset.range (M + 1), f M r * (1 - u * v * q ^ M)) =
        (∑ r ∈ Finset.range (M + 1), QAnalogue.qBinom q M r * qPochhammer u q (M - r + 1) *
          qPochhammer v q r * u ^ r) + ∑ r ∈ Finset.range (M + 1), q ^ (M - r) *
          QAnalogue.qBinom q M r * qPochhammer u q (M - r) * qPochhammer v q (r + 1) *
          u ^ (r + 1) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_; dsimp only [f]
      rw [TauCeti.qPochhammer_succ u q (M - r), TauCeti.qPochhammer_succ v q r, pow_succ' u r,
        show q ^ M = q ^ (M - r) * q ^ r by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hr))]]; ring
    have hA : (∑ r ∈ Finset.range (M + 1), QAnalogue.qBinom q M r * qPochhammer u q (M - r + 1) *
        qPochhammer v q r * u ^ r) = qPochhammer u q (M + 1) + ∑ r ∈ Finset.range M,
        QAnalogue.qBinom q M (r + 1) * qPochhammer u q (M - r) * qPochhammer v q (r + 1) *
          u ^ (r + 1) := by
      rw [Finset.sum_range_succ' _ M, add_comm]; simp only [Nat.sub_zero,
        QAnalogue.qBinom_zero_right, one_mul, TauCeti.qPochhammer_zero, mul_one, pow_zero]
      exact congrArg (qPochhammer u q (M + 1) + ·) (Finset.sum_congr rfl fun r hr ↦ by
        rw [show M - (r + 1) + 1 = M - r by have := Finset.mem_range.mp hr; omega])
    have hB : (∑ r ∈ Finset.range (M + 1), q ^ (M - r) * QAnalogue.qBinom q M r *
        qPochhammer u q (M - r) * qPochhammer v q (r + 1) * u ^ (r + 1)) =
      (∑ r ∈ Finset.range M, q ^ (M - r) * QAnalogue.qBinom q M r * qPochhammer u q (M - r) *
        qPochhammer v q (r + 1) * u ^ (r + 1)) + qPochhammer v q (M + 1) * u ^ (M + 1) := by
      rw [Finset.sum_range_succ _ M]; simp [QAnalogue.qBinom_self]
    have hmid : (∑ r ∈ Finset.range M, QAnalogue.qBinom q M (r + 1) * qPochhammer u q (M - r) *
          qPochhammer v q (r + 1) * u ^ (r + 1)) +
        (∑ r ∈ Finset.range M, q ^ (M - r) * QAnalogue.qBinom q M r * qPochhammer u q (M - r) *
          qPochhammer v q (r + 1) * u ^ (r + 1)) = ∑ r ∈ Finset.range M, f (M + 1) (r + 1) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp only [f]
      rw [show M + 1 - (r + 1) = M - r by omega, QAnalogue.qBinom_succ_succ']; ring
    rw [TauCeti.qPochhammer_succ, ← ih, Finset.sum_mul, hsplit, hA, hB,
      Finset.sum_range_succ (f (M + 1)) (M + 1), Finset.sum_range_succ' (f (M + 1)) M]
    have h0 : f (M + 1) 0 = qPochhammer u q (M + 1) := by simp [f]
    have hM1 : f (M + 1) (M + 1) = qPochhammer v q (M + 1) * u ^ (M + 1) := by
      simp [f, QAnalogue.qBinom_self]
    linear_combination h0 + hM1 - hmid

private lemma heine_third_finite_field {K : Type*} [Field K] {a b c q : K}
    (hq0 : q ≠ 0) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (N : ℕ)
    (hqN : qPochhammer q q N ≠ 0) (hcN : qPochhammer c q N ≠ 0) :
    (∑ k ∈ Finset.range (N + 1),
        (qPochhammer (a * b / c) q (N - k) / qPochhammer q q (N - k)) *
          (qPochhammer (c / a) q k * qPochhammer (c / b) q k /
            (qPochhammer q q k * qPochhammer c q k) * (a * b / c) ^ k)) =
      qPochhammer a q N * qPochhammer b q N / (qPochhammer q q N * qPochhammer c q N) := by
  let G : ℕ → ℕ → K := fun j s ↦ ((-1 : K) ^ j * q ^ j.choose 2 * (c / a) ^ j * qPochhammer a q j
      / (qPochhammer q q j * qPochhammer c q j)) * (qPochhammer (a * b / c) q (N - (j + s)) /
        qPochhammer q q (N - (j + s)) * (qPochhammer (c / b) q (j + s) / qPochhammer q q s) *
      (a * b / c) ^ (j + s))
  have hLHS : (∑ k ∈ Finset.range (N + 1), (qPochhammer (a * b / c) q (N - k) /
        qPochhammer q q (N - k)) * (qPochhammer (c / a) q k * qPochhammer (c / b) q k /
          (qPochhammer q q k * qPochhammer c q k) * (a * b / c) ^ k)) =
      ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1), G j (k - j) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hqk := qPochhammer_ne_zero_of_le' hkN hqN; have hck := qPochhammer_ne_zero_of_le' hkN hcN
    rw [Finset.sum_congr rfl (fun j hj ↦ by
      have hjk := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hqkj := qPochhammer_ne_zero_of_le' ((Nat.sub_le k j).trans hkN) hqN
      dsimp only [G]; rw [Nat.add_sub_of_le hjk, qPochhammer_inv_pow_eq hq0 hjk hqkj,
        show c * q ^ k / a = (c / a) * q ^ k by ring, mul_pow, ← pow_mul]
      field_simp [hqk, qPochhammer_ne_zero_of_le' (Nat.sub_le N k) hqN,
        qPochhammer_ne_zero_of_le' (hjk.trans hkN) hqN, hqkj,
        qPochhammer_ne_zero_of_le' (hjk.trans hkN) hcN, hck, pow_ne_zero (k * j) hq0] :
      ∀ j ∈ Finset.range (k + 1), G j (k - j) =
        (qPochhammer (a * b / c) q (N - k) / qPochhammer q q (N - k) * qPochhammer (c / b) q k /
          qPochhammer q q k * (a * b / c) ^ k) * (qPochhammer ((q ^ k)⁻¹) q j *
          qPochhammer a q j / (qPochhammer q q j * qPochhammer c q j) * (c * q ^ k / a) ^ j)),
      ← Finset.mul_sum, sum_qChuVandermonde (K := K) hq0 ha0 hqk hck (n := k)]
    field_simp [hqk, hck]
  have hRHS : (∑ j ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N - j + 1), G j s) =
      (qPochhammer a q N / qPochhammer q q N) * ∑ j ∈ Finset.range (N + 1),
        qPochhammer ((q ^ N)⁻¹) q j * qPochhammer (c / b) q j /
          (qPochhammer q q j * qPochhammer c q j) * (b * q ^ N) ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN := Nat.le_of_lt_succ (Finset.mem_range.mp hj); let M := N - j
    have hqM := qPochhammer_ne_zero_of_le' (Nat.sub_le N j) hqN
    have hqj := qPochhammer_ne_zero_of_le' hjN hqN; have hcj := qPochhammer_ne_zero_of_le' hjN hcN
    rw [Finset.sum_congr rfl (fun s hs ↦ by
      have hsM := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      have hqs := qPochhammer_ne_zero_of_le' (hsM.trans (Nat.sub_le N j)) hqN
      have hqMs := qPochhammer_ne_zero_of_le' ((Nat.sub_le M s).trans (Nat.sub_le N j)) hqN
      dsimp only [G]
      rw [show N - (j + s) = M - s by omega, TauCeti.qPochhammer_add (c / b) q j s,
        pow_add (a * b / c) j s, qBinom_eq_qPochhammer_div hsM hqs hqMs,
        ← show (c / a) ^ j * (a * b / c) ^ j = b ^ j by
          rw [← mul_pow]; congr 1; field_simp [ha0, hc0]]
      have hqM_ : qPochhammer q q M ≠ 0 := hqM
      field_simp [hqj, hcj, hqM_, hqs, hqMs] : ∀ s ∈ Finset.range (M + 1), G j s =
        ((-1 : K) ^ j * q ^ j.choose 2 * b ^ j * qPochhammer a q j * qPochhammer (c / b) q j /
          (qPochhammer q q j * qPochhammer c q j * qPochhammer q q M)) *
        (QAnalogue.qBinom q M s * qPochhammer (a * b / c) q (M - s) *
          qPochhammer ((c / b) * q ^ j) q s * (a * b / c) ^ s)),
      ← Finset.mul_sum, sum_qBinom_qPochhammer_mul,
      show a * b / c * (c / b * q ^ j) = a * q ^ j by field_simp [hb0, hc0]]
    dsimp only [M]; rw [qPochhammer_inv_pow_eq hq0 hjN hqM, mul_pow, ← pow_mul,
      show qPochhammer a q N = qPochhammer a q j * qPochhammer (a * q ^ j) q (N - j) by
        rw [← TauCeti.qPochhammer_add, Nat.add_sub_of_le hjN]]
    field_simp [hqj, hcj, hqM, hqN, pow_ne_zero (N * j) hq0]
  have hchu2 := sum_qChuVandermonde (K := K) hq0 (div_ne_zero hc0 hb0) hqN hcN (n := N)
  rw [show c * q ^ N / (c / b) = b * q ^ N by field_simp [hb0, hc0],
    show c / (c / b) = b by field_simp [hb0, hc0]] at hchu2
  rw [hLHS, sum_range_sum_range_sub N G, hRHS, hchu2, div_mul_div_comm]

private lemma phi21_at_zero [CompleteSpace 𝕜] (a b c z : 𝕜) (hz : ‖z‖ < 1) (hc1 : 1 - c ≠ 0) :
    phi21 a b c 0 z = 1 + (1 - a) * (1 - b) / (1 - c) * (z / (1 - z)) := by
  have hc_inf : ∀ k : ℕ, c * (0 : 𝕜) ^ k ≠ 1 := fun k hk ↦ by
    cases k with
    | zero => exact hc1 (sub_eq_zero.mpr (by simpa using hk.symm))
    | succ k => simp at hk
  rw [phi21_eq_tsum, (summable_phi21_term a b (by norm_num : ‖(0 : 𝕜)‖ < 1) hz
    hc_inf).tsum_eq_zero_add, show (∑' k : ℕ, qPochhammer a 0 (k + 1) * qPochhammer b 0 (k + 1) /
      (qPochhammer 0 0 (k + 1) * qPochhammer c 0 (k + 1)) * z ^ (k + 1)) =
      (1 - a) * (1 - b) / (1 - c) * z * ∑' k : ℕ, z ^ k by
      rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
      simp only [TauCeti.qPochhammer_zero_right_succ, sub_zero, one_mul, pow_succ']; ring,
    tsum_geometric_of_norm_lt_one hz]
  simp only [TauCeti.qPochhammer_zero, mul_one, pow_zero, div_one]; ring

private lemma heine_third_transform [CompleteSpace 𝕜] {a b c q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (habz : ‖a * b * z / c‖ < 1) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hc : ∀ k : ℕ, c * q ^ k ≠ 1) :
    phi21 a b c q z =
      (TauCeti.qPochhammerInf (a * b * z / c) q / TauCeti.qPochhammerInf z q) *
        phi21 (c / a) (c / b) c q (a * b * z / c) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hc1 := fun hz0 ↦ hc 0 (by rw [pow_zero, mul_one]; exact (sub_eq_zero.mp hz0).symm)
    have hz1 : 1 - z ≠ 0 :=
      fun hz0 ↦ by rw [(sub_eq_zero.mp hz0).symm, norm_one] at hz; exact lt_irrefl 1 hz
    have hczab : c - a * b * z ≠ 0 := fun h ↦ by
      have h1 : 1 - a * b * z / c = 0 := by
        rw [show 1 - a * b * z / c = (c - a * b * z) / c by field_simp [hc0], h, zero_div]
      rw [(sub_eq_zero.mp h1).symm, norm_one] at habz; exact lt_irrefl 1 habz
    rw [phi21_at_zero a b c z hz hc1, phi21_at_zero (c / a) (c / b) c (a * b * z / c) habz hc1,
      TauCeti.qPochhammerInf_zero_right, TauCeti.qPochhammerInf_zero_right,
      show 1 - a * b * z / c = (c - a * b * z) / c by field_simp [hc0]]
    field_simp [ha0, hb0, hc0, hc1, hz1, hczab]; ring
  · have hs2 : Summable fun k : ℕ ↦ ‖qPochhammer (c / a) q k * qPochhammer (c / b) q k /
        (qPochhammer q q k * qPochhammer c q k) * ((a * b / c) * z) ^ k‖ := by
      simpa only [show (a * b / c) * z = a * b * z / c by ring] using
        summable_norm_phi21_term (c / a) (c / b) hq habz hc
    rw [phi21_eq_tsum, phi21_eq_tsum, show a * b * z / c = (a * b / c) * z by ring,
      ← tsum_qBinomial (a * b / c) hq hz, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
        (summable_norm_qBinomial_term (a * b / c) hq hz) hs2]
    symm; refine tsum_congr fun N ↦ ?_
    let f : ℕ → 𝕜 := fun k ↦ qPochhammer (a * b / c) q k / qPochhammer q q k * z ^ k
    let g : ℕ → 𝕜 := fun k ↦ qPochhammer (c / a) q k * qPochhammer (c / b) q k /
      (qPochhammer q q k * qPochhammer c q k) * ((a * b / c) * z) ^ k
    change (∑ k ∈ Finset.range (N + 1), f k * g (N - k)) = _
    rw [← Finset.sum_range_reflect (fun k ↦ f k * g (N - k)) (N + 1),
      show (∑ j ∈ Finset.range (N + 1), f (N + 1 - 1 - j) * g (N - (N + 1 - 1 - j))) =
        (∑ k ∈ Finset.range (N + 1), (qPochhammer (a * b / c) q (N - k) /
            qPochhammer q q (N - k)) * (qPochhammer (c / a) q k * qPochhammer (c / b) q k /
            (qPochhammer q q k * qPochhammer c q k) * (a * b / c) ^ k)) * z ^ N by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk); dsimp only [f, g]
      rw [show N + 1 - 1 - k = N - k by omega, Nat.sub_sub_self hkn, mul_pow,
        ← show z ^ (N - k) * z ^ k = z ^ N by rw [← pow_add, Nat.sub_add_cancel hkn]]; ring,
      heine_third_finite_field hq0 ha0 hb0 hc0 N
        (qPochhammer_self_ne_zero_of_norm_lt_one hq N) (qPochhammer_ne_zero_of_forall hc N)]

end HeineTransforms

/-! ### Hall's ${}_3\phi_2$ transformation -/

section HallTransform

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Absolute summability of the ${}_3\phi_2(a_1, a_2, a_3; b_1, b_2 \mid q; z)$ series. -/
private
theorem summable_norm_phi32_term (a₁ a₂ a₃ : 𝕜) {b₁ b₂ q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hb₁ : ∀ k : ℕ, b₁ * q ^ k ≠ 1) (hb₂ : ∀ k : ℕ, b₂ * q ^ k ≠ 1) :
    Summable fun k : ℕ ↦
      ‖TauCeti.qPochhammer a₁ q k * TauCeti.qPochhammer a₂ q k * TauCeti.qPochhammer a₃ q k /
          (TauCeti.qPochhammer q q k *
            (TauCeti.qPochhammer b₁ q k * TauCeti.qPochhammer b₂ q k)) * z ^ k‖ := by
  refine (summable_norm_basicHypergeomTerm_of_eq_succ (r := 3) (s := 2) rfl ![a₁, a₂, a₃]
    (b := ![b₁, b₂]) hq hz fun j k ↦ by fin_cases j <;> [exact hb₁ k; exact hb₂ k]).congr
    fun k ↦ ?_
  rw [basicHypergeomTerm_def, Fin.prod_univ_three, Fin.prod_univ_two,
    show ((1 : ℤ) + (2 : ℕ) - (3 : ℕ)) = 0 from rfl, zpow_zero, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_assoc]

/-- Summability of the ${}_3\phi_2(a_1, a_2, a_3; b_1, b_2 \mid q; z)$ series. -/
private theorem summable_phi32_term (a₁ a₂ a₃ : 𝕜) {b₁ b₂ q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hb₁ : ∀ k : ℕ, b₁ * q ^ k ≠ 1) (hb₂ : ∀ k : ℕ, b₂ * q ^ k ≠ 1) :
    Summable fun k : ℕ ↦
      TauCeti.qPochhammer a₁ q k * TauCeti.qPochhammer a₂ q k * TauCeti.qPochhammer a₃ q k /
        (TauCeti.qPochhammer q q k *
          (TauCeti.qPochhammer b₁ q k * TauCeti.qPochhammer b₂ q k)) * z ^ k :=
  (summable_norm_phi32_term a₁ a₂ a₃ hq hz hb₁ hb₂).of_norm

private lemma phi32_hall_transform {a₁ a₂ a₃ b₁ b₂ q : 𝕜} (hq : ‖q‖ < 1)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (ha₃_lt : ‖a₃‖ < 1) (hb₂a₃ : ‖b₂ / a₃‖ < 1) (hz : ‖b₁ * b₂ / (a₁ * a₂ * a₃)‖ < 1)
    (hb₁_inf : ∀ k : ℕ, b₁ * q ^ k ≠ 1) (hb₂_inf : ∀ k : ℕ, b₂ * q ^ k ≠ 1)
    (hba_inf : ∀ k : ℕ, b₁ * b₂ / (a₁ * a₂) * q ^ k ≠ 1) :
    phi32 a₁ a₂ a₃ b₁ b₂ q (b₁ * b₂ / (a₁ * a₂ * a₃)) =
      (TauCeti.qPochhammerInf (b₂ / a₃) q *
          TauCeti.qPochhammerInf (b₁ * b₂ / (a₁ * a₂)) q) /
        (TauCeti.qPochhammerInf b₂ q *
          TauCeti.qPochhammerInf (b₁ * b₂ / (a₁ * a₂ * a₃)) q) *
        phi32 (b₁ / a₁) (b₁ / a₂) a₃ b₁ (b₁ * b₂ / (a₁ * a₂)) q (b₂ / a₃) := by
  let z := b₁ * b₂ / (a₁ * a₂ * a₃); have hz' : ‖z‖ < 1 := hz
  have hb₂_ne := TauCeti.qPochhammerInf_ne_zero hq hb₂_inf
  have ha₃_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha₃_lt
  have hz_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz'
  have hba_ne := TauCeti.qPochhammerInf_ne_zero hq hba_inf
  let F : ℕ → ℕ → 𝕜 := fun n m ↦ (qPochhammer a₁ q n * qPochhammer a₂ q n /
      (qPochhammer q q n * qPochhammer b₁ q n) * z ^ n) * (qPochhammer (b₂ / a₃) q m /
    qPochhammer q q m * (a₃ * q ^ n) ^ m)
  have hF_sum : Summable (Function.uncurry F) := (summable_uncurry_mul_qPow hq
    (summable_norm_phi21_term a₁ a₂ hq hz' hb₁_inf)
    (summable_norm_qBinomial_term (b₂ / a₃) hq ha₃_lt)).congr fun p ↦ by
      dsimp only [Function.uncurry, F]; rw [mul_pow, ← pow_mul]; ring
  let G : ℕ → ℕ → 𝕜 := fun m k ↦ (qPochhammer (b₁ / a₁) q k * qPochhammer (b₁ / a₂) q k /
      (qPochhammer q q k * qPochhammer b₁ q k) * (b₂ / a₃) ^ k) * (qPochhammer z q m /
    qPochhammer q q m * (a₃ * q ^ k) ^ m)
  have hG_sum : Summable (Function.uncurry G) := ((summable_uncurry_mul_qPow hq
    (summable_norm_phi21_term (b₁ / a₁) (b₁ / a₂) hq hb₂a₃ hb₁_inf)
    (summable_norm_qBinomial_term z hq ha₃_lt)).comp_injective
      (Equiv.prodComm ℕ ℕ).injective).congr fun p ↦ by
      dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap, Function.uncurry, G]
      rw [mul_pow, ← pow_mul]; ring
  have hrow : ∀ n : ℕ, (qPochhammerInf a₃ q / qPochhammerInf b₂ q) * (∑' m : ℕ, F n m) =
      qPochhammer a₁ q n * qPochhammer a₂ q n * qPochhammer a₃ q n /
        (qPochhammer q q n * (qPochhammer b₁ q n * qPochhammer b₂ q n)) * z ^ n := fun n ↦ by
    have ha₃n := norm_mul_pow_lt_one' hq ha₃_lt n; dsimp only [F]
    rw [tsum_mul_left, tsum_qBinomial (b₂ / a₃) hq ha₃n,
      show (b₂ / a₃) * (a₃ * q ^ n) = b₂ * q ^ n by field_simp [ha₃],
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a₃ n,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq b₂ n]
    set Ib := qPochhammerInf (b₂ * q ^ n) q
    have hIb : Ib ≠ 0 := qPochhammerInf_shift_ne_zero hq hb₂_ne n
    field_simp [TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha₃n, hb₂_ne, hIb,
      qPochhammer_of_inf_ne_zero hq ha₃_ne n, qPochhammer_ne_zero_of_forall hb₂_inf n,
      qPochhammer_self_ne_zero_of_norm_lt_one hq n, qPochhammer_ne_zero_of_forall hb₁_inf n]
  have hcol : ∀ m : ℕ, (qPochhammerInf a₃ q / qPochhammerInf b₂ q) * (∑' n : ℕ, F n m) =
      ((qPochhammerInf (b₂ / a₃) q * qPochhammerInf a₃ q) /
        (qPochhammerInf b₂ q * qPochhammerInf z q)) * (∑' k : ℕ, G m k) := fun m ↦ by
    have hzm := norm_mul_pow_lt_one' hq hz' m
    have hzab : a₁ * a₂ * (z * q ^ m) / b₁ = (b₂ / a₃) * q ^ m := by
      dsimp only [z]; field_simp [ha₁, ha₂, ha₃, hb₁]
    rw [show (fun n : ℕ ↦ F n m) = fun n ↦ (qPochhammer (b₂ / a₃) q m / qPochhammer q q m *
        a₃ ^ m) * (qPochhammer a₁ q n * qPochhammer a₂ q n / (qPochhammer q q n *
          qPochhammer b₁ q n) * (z * q ^ m) ^ n) by
      ext n; dsimp only [F]; rw [mul_pow, ← pow_mul, mul_comm n m]; ring, tsum_mul_left,
      ← phi21_eq_tsum, heine_third_transform hq hzm (hzab ▸ norm_mul_pow_lt_one' hq hb₂a₃ m) ha₁
        ha₂ hb₁ hb₁_inf, show (fun k : ℕ ↦ G m k) = fun k ↦ (qPochhammer z q m /
          qPochhammer q q m * a₃ ^ m) * (qPochhammer (b₁ / a₁) q k * qPochhammer (b₁ / a₂) q k /
          (qPochhammer q q k * qPochhammer b₁ q k) * (b₂ / a₃ * q ^ m) ^ k) by
      ext k; dsimp only [G]; rw [mul_pow, mul_pow, ← pow_mul, mul_comm k m]; ring, tsum_mul_left,
      ← phi21_eq_tsum, hzab, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (b₂ / a₃) m,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq z m]
    field_simp [hb₂_ne, hz_ne, TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hzm,
      qPochhammer_self_ne_zero_of_norm_lt_one hq m, qPochhammer_of_inf_ne_zero hq hz_ne m]
  have hG_col : ∀ k : ℕ, ((qPochhammerInf (b₂ / a₃) q * qPochhammerInf a₃ q) /
          (qPochhammerInf b₂ q * qPochhammerInf z q)) * (∑' m : ℕ, G m k) =
        ((qPochhammerInf (b₂ / a₃) q * qPochhammerInf (b₁ * b₂ / (a₁ * a₂)) q) /
          (qPochhammerInf b₂ q * qPochhammerInf z q)) * (qPochhammer (b₁ / a₁) q k *
            qPochhammer (b₁ / a₂) q k * qPochhammer a₃ q k / (qPochhammer q q k *
            (qPochhammer b₁ q k * qPochhammer (b₁ * b₂ / (a₁ * a₂)) q k)) * (b₂ / a₃) ^ k) :=
    fun k ↦ by
    have ha₃k := norm_mul_pow_lt_one' hq ha₃_lt k; dsimp only [G]
    rw [tsum_mul_left, tsum_qBinomial z hq ha₃k,
      show z * (a₃ * q ^ k) = (b₁ * b₂ / (a₁ * a₂)) * q ^ k by dsimp only [z]; field_simp [ha₃],
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a₃ k,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (b₁ * b₂ / (a₁ * a₂)) k]
    set Pba := qPochhammer (b₁ * b₂ / (a₁ * a₂)) q k
    have hPba : Pba ≠ 0 := qPochhammer_ne_zero_of_forall hba_inf k
    set Iba := qPochhammerInf (b₁ * b₂ / (a₁ * a₂) * q ^ k) q
    have hIba : Iba ≠ 0 := qPochhammerInf_shift_ne_zero hq hba_ne k
    field_simp [hb₂_ne, hz_ne, TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha₃k,
      qPochhammer_of_inf_ne_zero hq ha₃_ne k, hIba,
      qPochhammer_self_ne_zero_of_norm_lt_one hq k, qPochhammer_ne_zero_of_forall hb₁_inf k, hPba]
  rw [phi32_eq_tsum, phi32_eq_tsum, ← tsum_congr hrow, tsum_mul_left, hF_sum.tsum_comm.symm,
    ← tsum_mul_left, tsum_congr hcol, tsum_mul_left, hG_sum.tsum_comm.symm,
    ← tsum_mul_left, tsum_congr hG_col, tsum_mul_left]

end HallTransform

/-! ### Rogers--Fine identity -/

section RogersFine

private lemma sq_sub_succ (n : ℕ) : (n + 1) ^ 2 - (n + 1) = (n ^ 2 - n) + 2 * n := by
  have : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  omega

/-- Finite partial-sum shift identity for the Rogers--Fine series over any field `K`. -/
theorem rogersFine_step {K : Type*} [Field K] (α β q w : K) (M : ℕ)
    (hβ0 : β ≠ 0) (hβ : TauCeti.qPochhammer β q (M + 1) ≠ 0) (hw : 1 - w ≠ 0) :
    (∑ n ∈ Finset.range (M + 1),
        TauCeti.qPochhammer α q n / TauCeti.qPochhammer β q n * w ^ n) =
      (1 - α * w) / (1 - w) +
        ((1 - α) * (1 - α * w * q / β) * β * w / ((1 - β) * (1 - w))) *
          (∑ n ∈ Finset.range (M + 1),
            TauCeti.qPochhammer (α * q) q n / TauCeti.qPochhammer (β * q) q n * (w * q) ^ n) -
        TauCeti.qPochhammer α q (M + 1) * (1 - α * w * q ^ (M + 1)) * w ^ (M + 1) /
          (TauCeti.qPochhammer β q (M + 1) * (1 - w)) := by
  have hβ_split := TauCeti.qPochhammer_succ_left β q M
  have h1β : 1 - β ≠ 0 := left_ne_zero_of_mul (hβ_split ▸ hβ)
  have hβqM : qPochhammer (β * q) q M ≠ 0 := right_ne_zero_of_mul (hβ_split ▸ hβ)
  let c : ℕ → K := fun m ↦ qPochhammer (α * q) q m / qPochhammer (β * q) q m
  let Sw := ∑ m ∈ Finset.range (M + 1), c m * w ^ m
  have hc_step : ∀ k ∈ Finset.range M,
      (c (k + 1) - c k) * w ^ (k + 1) = (β * c (k + 1) - α * c k) * (w * q) ^ (k + 1) := by
    intro k hk; have hβqk1 := qPochhammer_ne_zero_of_le' (Finset.mem_range.mp hk) hβqM
    have hβqk := qPochhammer_ne_zero_of_le' (Nat.le_succ k) hβqk1
    have h1βqk := right_ne_zero_of_mul (TauCeti.qPochhammer_succ (β * q) q k ▸ hβqk1)
    dsimp only [c]; rw [TauCeti.qPochhammer_succ (α * q) q k,
      TauCeti.qPochhammer_succ (β * q) q k, mul_pow, pow_succ' q k]
    set Q := qPochhammer (β * q) q k; have hQ : Q ≠ 0 := hβqk
    set D := 1 - (β * q) * q ^ k; have hD : D ≠ 0 := h1βqk; field_simp [hQ, hD]; ring
  have hsum_ab (A B u : K) :
      (∑ k ∈ Finset.range M, (A * c (k + 1) - B * c k) * u ^ (k + 1)) =
        (A - B * u) * (∑ m ∈ Finset.range (M + 1), c m * u ^ m) - A + B * c M * u ^ (M + 1) := by
    have h1 : (∑ k ∈ Finset.range M, c (k + 1) * u ^ (k + 1)) + 1 =
        ∑ m ∈ Finset.range (M + 1), c m * u ^ m := by rw [Finset.sum_range_succ' _ M]; simp [c]
    have h2 : (∑ k ∈ Finset.range M, c k * u ^ k) + c M * u ^ M =
        ∑ m ∈ Finset.range (M + 1), c m * u ^ m := (Finset.sum_range_succ _ M).symm
    rw [show (∑ k ∈ Finset.range M, (A * c (k + 1) - B * c k) * u ^ (k + 1)) =
        A * (∑ k ∈ Finset.range M, c (k + 1) * u ^ (k + 1)) -
          B * u * (∑ k ∈ Finset.range M, c k * u ^ k) by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring]
    linear_combination A * h1 - B * u * h2
  have hsum_eq := Finset.sum_congr rfl hc_step
  have hL := hsum_ab 1 1 w; simp only [one_mul] at hL
  rw [hL, hsum_ab β α (w * q), mul_pow] at hsum_eq
  have hS_rel : (1 - w) * Sw = (1 - β) + (β - α * w * q) *
      (∑ m ∈ Finset.range (M + 1), c m * (w * q) ^ m) - (1 - α * q ^ (M + 1)) * c M * w ^ (M + 1)
    := by linear_combination hsum_eq
  have hLHS_split : (∑ n ∈ Finset.range (M + 1), qPochhammer α q n / qPochhammer β q n * w ^ n) =
      1 + ((1 - α) * w / (1 - β)) * (Sw - c M * w ^ M) := by
    rw [Finset.sum_range_succ' _ M, show Sw = (∑ m ∈ Finset.range M, c m * w ^ m) + c M * w ^ M
      from Finset.sum_range_succ _ M, add_sub_cancel_right]
    simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one]
    rw [add_comm, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [c]; rw [TauCeti.qPochhammer_succ_left α q m,
      TauCeti.qPochhammer_succ_left β q m, pow_succ' w m]; field_simp [h1β]
  rw [hLHS_split]; apply mul_left_cancel₀ hw
  rw [show (1 - w) * (1 + ((1 - α) * w / (1 - β)) * (Sw - c M * w ^ M)) =
      (1 - w) + ((1 - α) * w / (1 - β)) * ((1 - w) * Sw - (1 - w) * c M * w ^ M) by ring, hS_rel]
  dsimp only [c]; rw [TauCeti.qPochhammer_succ_left α q M,
    TauCeti.qPochhammer_succ_left β q M, pow_succ' w M]
  set S' := ∑ m ∈ Finset.range (M + 1),
    qPochhammer (α * q) q m / qPochhammer (β * q) q m * (w * q) ^ m
  field_simp [hβ0, h1β, hβqM, hw, hβ]; ring

/-- Finite $N$-iteration of the Rogers--Fine shift identity with explicit remainder over any field
`K`: for $\beta \ne 0$, $(\beta; q)_{N + M + 1} \ne 0$, and $(w; q)_N \ne 0$. -/
theorem rogersFine_iter {K : Type*} [Field K] (α β q w : K) (N M : ℕ)
    (hβ0 : β ≠ 0) (hβ : TauCeti.qPochhammer β q (N + M + 1) ≠ 0)
    (hw : TauCeti.qPochhammer w q N ≠ 0) :
    (∑ n ∈ Finset.range (M + 1),
        TauCeti.qPochhammer α q n / TauCeti.qPochhammer β q n * w ^ n) =
      (∑ k ∈ Finset.range N,
        (TauCeti.qPochhammer α q k * TauCeti.qPochhammer (α * w * q / β) q k *
            β ^ k * w ^ k * q ^ (k ^ 2 - k) * (1 - α * w * q ^ (2 * k))) /
          (TauCeti.qPochhammer β q k * TauCeti.qPochhammer w q (k + 1))) +
        (TauCeti.qPochhammer α q N * TauCeti.qPochhammer (α * w * q / β) q N *
            β ^ N * w ^ N * q ^ (N ^ 2 - N) /
          (TauCeti.qPochhammer β q N * TauCeti.qPochhammer w q N)) *
          (∑ n ∈ Finset.range (M + 1),
            TauCeti.qPochhammer (α * q ^ N) q n / TauCeti.qPochhammer (β * q ^ N) q n *
              (w * q ^ N) ^ n) -
        ∑ k ∈ Finset.range N,
          (TauCeti.qPochhammer α q (k + M + 1) * TauCeti.qPochhammer (α * w * q / β) q k *
              β ^ k * w ^ (k + M + 1) * q ^ (k ^ 2 + k * M) *
              (1 - α * w * q ^ (2 * k + M + 1))) /
            (TauCeti.qPochhammer β q (k + M + 1) * TauCeti.qPochhammer w q (k + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0; cases N with
    | zero => simp
    | succ N =>
      have h1w := left_ne_zero_of_mul (TauCeti.qPochhammer_succ_left w 0 N ▸ hw)
      have hstep := rogersFine_step α β 0 w M hβ0 (qPochhammer_ne_zero_of_le' (by omega) hβ) h1w
      have hS0 : (∑ n ∈ Finset.range (M + 1),
          qPochhammer (α * 0) 0 n / qPochhammer (β * 0) 0 n * (w * 0) ^ n) = 1 := by
        rw [Finset.sum_range_succ' _ M]; simp
      have hrem : (∑ k ∈ Finset.range (N + 1), (qPochhammer α 0 (k + M + 1) *
            qPochhammer (α * w * 0 / β) 0 k * β ^ k * w ^ (k + M + 1) *
            (0 : K) ^ (k ^ 2 + k * M) * (1 - α * w * (0 : K) ^ (2 * k + M + 1))) /
            (qPochhammer β 0 (k + M + 1) * qPochhammer w 0 (k + 1))) =
          qPochhammer α 0 (M + 1) * (1 - α * w * (0 : K) ^ (M + 1)) * w ^ (M + 1) /
            (qPochhammer β 0 (M + 1) * (1 - w)) := by
        rw [Finset.sum_range_succ' _ N, Finset.sum_eq_zero (fun k _ ↦ by
          rw [zero_pow (by nlinarith : (k + 1) ^ 2 + (k + 1) * M ≠ 0), mul_zero, zero_mul,
            zero_div]), zero_add]; simp
      rw [hS0, mul_one] at hstep; rw [hrem]
      cases N with
      | zero =>
        rw [Finset.sum_range_one, zero_add, hstep]; simp [TauCeti.qPochhammer_zero_right_succ]
      | succ N =>
      have hsum_t : (∑ k ∈ Finset.range (N + 1 + 1), (qPochhammer α 0 k *
            qPochhammer (α * w * 0 / β) 0 k * β ^ k * w ^ k * (0 : K) ^ (k ^ 2 - k) *
            (1 - α * w * (0 : K) ^ (2 * k))) / (qPochhammer β 0 k * qPochhammer w 0 (k + 1))) =
          (1 - α * w) / (1 - w) +
            (1 - α) * (1 - α * w * 0 / β) * β * w / ((1 - β) * (1 - w)) := by
        rw [Finset.sum_range_succ' _ (N + 1), Finset.sum_range_succ' _ N, Finset.sum_eq_zero
          (fun k _ ↦ by have : k + 1 + 1 < (k + 1 + 1) ^ 2 := by nlinarith
                        rw [zero_pow (by omega : (k + 1 + 1) ^ 2 - (k + 1 + 1) ≠ 0), mul_zero,
                          zero_mul, zero_div]), zero_add]
        simp [TauCeti.qPochhammer_zero_right_succ]; ring
      have hgt : N + 1 + 1 < (N + 1 + 1) ^ 2 := by nlinarith
      rw [hsum_t, zero_pow (by omega : (N + 1 + 1) ^ 2 - (N + 1 + 1) ≠ 0)]
      simpa [mul_zero, zero_div] using hstep
  · induction N generalizing α β w with
    | zero => simp
    | succ N ih =>
      have hβqN : qPochhammer (β * q) q (N + M + 1) ≠ 0 := right_ne_zero_of_mul
        (TauCeti.qPochhammer_succ_left β q (N + M + 1) ▸ (show qPochhammer β q (N + M + 1 + 1) ≠ 0
          by rwa [show N + M + 1 + 1 = N + 1 + M + 1 by omega]))
      let T (a b u : K) (k : ℕ) := (qPochhammer a q k * qPochhammer (a * u * q / b) q k *
        b ^ k * u ^ k * q ^ (k ^ 2 - k) * (1 - a * u * q ^ (2 * k))) /
        (qPochhammer b q k * qPochhammer u q (k + 1))
      let R (a b u : K) (k : ℕ) := (qPochhammer a q (k + M + 1) * qPochhammer (a * u * q / b) q k
        * b ^ k * u ^ (k + M + 1) * q ^ (k ^ 2 + k * M) * (1 - a * u * q ^ (2 * k + M + 1))) /
        (qPochhammer b q (k + M + 1) * qPochhammer u q (k + 1))
      let S (a b u : K) :=
        ∑ n ∈ Finset.range (M + 1), qPochhammer a q n / qPochhammer b q n * u ^ n
      rw [rogersFine_step α β q w M hβ0 (qPochhammer_ne_zero_of_le' (by omega) hβ)
          (left_ne_zero_of_mul (TauCeti.qPochhammer_succ_left w q N ▸ hw)),
        ih (α * q) (β * q) (w * q) (mul_ne_zero hβ0 hq0) hβqN
          (right_ne_zero_of_mul (TauCeti.qPochhammer_succ_left w q N ▸ hw))]
      have hfac : (α * q) * (w * q) * q / (β * q) = (α * w * q / β) * q := by
        field_simp [hβ0, hq0]
      let c := (1 - α) * (1 - α * w * q / β) * β * w / ((1 - β) * (1 - w))
      have hshift_t : c * (∑ k ∈ Finset.range N, T (α * q) (β * q) (w * q) k) +
            (1 - α * w) / (1 - w) = ∑ k ∈ Finset.range (N + 1), T α β w k := by
        rw [Finset.sum_range_succ' _ N, Finset.mul_sum]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) (by simp [T])
        dsimp only [c, T]; rw [hfac, TauCeti.qPochhammer_succ_left α q k,
          TauCeti.qPochhammer_succ_left (α * w * q / β) q k, TauCeti.qPochhammer_succ_left β q k,
          TauCeti.qPochhammer_succ_left w q (k + 1), mul_pow, mul_pow, pow_succ' β k,
          pow_succ' w k, sq_sub_succ k, pow_add q (k ^ 2 - k) (2 * k), two_mul k, pow_add q k k,
          show 2 * (k + 1) = 2 * k + 2 by omega, pow_add q (2 * k) 2]
        simp only [div_eq_mul_inv, mul_inv]; ring
      have hshift_tail : c * ((qPochhammer (α * q) q N *
                qPochhammer ((α * q) * (w * q) * q / (β * q)) q N * (β * q) ^ N * (w * q) ^ N *
                q ^ (N ^ 2 - N) / (qPochhammer (β * q) q N * qPochhammer (w * q) q N)) *
              S (α * q * q ^ N) (β * q * q ^ N) (w * q * q ^ N)) =
          (qPochhammer α q (N + 1) * qPochhammer (α * w * q / β) q (N + 1) * β ^ (N + 1) *
              w ^ (N + 1) * q ^ ((N + 1) ^ 2 - (N + 1)) /
            (qPochhammer β q (N + 1) * qPochhammer w q (N + 1))) *
            S (α * q ^ (N + 1)) (β * q ^ (N + 1)) (w * q ^ (N + 1)) := by
        have hS_eq : S (α * q * q ^ N) (β * q * q ^ N) (w * q * q ^ N) =
            S (α * q ^ (N + 1)) (β * q ^ (N + 1)) (w * q ^ (N + 1)) := by
          dsimp only [S]; simp only [mul_assoc, ← pow_succ']
        dsimp only [c]; rw [hS_eq, hfac, TauCeti.qPochhammer_succ_left α q N,
          TauCeti.qPochhammer_succ_left (α * w * q / β) q N, TauCeti.qPochhammer_succ_left β q N,
          TauCeti.qPochhammer_succ_left w q N, mul_pow, mul_pow, pow_succ' β N, pow_succ' w N,
          sq_sub_succ N, pow_add q (N ^ 2 - N) (2 * N), two_mul N, pow_add q N N]
        simp only [div_eq_mul_inv, mul_inv]; ring
      have hshift_r : c * (∑ k ∈ Finset.range N, R (α * q) (β * q) (w * q) k) +
            qPochhammer α q (M + 1) * (1 - α * w * q ^ (M + 1)) * w ^ (M + 1) /
              (qPochhammer β q (M + 1) * (1 - w)) = ∑ k ∈ Finset.range (N + 1), R α β w k := by
        rw [Finset.sum_range_succ' _ N, Finset.mul_sum]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
          (by dsimp only [R]; simp [TauCeti.qPochhammer_succ_left w q 0]; ring)
        dsimp only [c, R]; rw [show k + 1 + M + 1 = k + M + 1 + 1 by omega, hfac,
          TauCeti.qPochhammer_succ_left α q (k + M + 1),
          TauCeti.qPochhammer_succ_left (α * w * q / β) q k,
          TauCeti.qPochhammer_succ_left β q (k + M + 1),
          TauCeti.qPochhammer_succ_left w q (k + 1), mul_pow, mul_pow, pow_succ' β k,
          pow_succ' w (k + M + 1), show (k + 1) ^ 2 + (k + 1) * M = k ^ 2 + k * M + k +
            (k + M + 1) by ring, pow_add q, pow_add q, pow_add q,
          show 2 * (k + 1) + M + 1 = (2 * k + M + 1) + 2 by omega, pow_add q (2 * k + M + 1) 2]
        simp only [div_eq_mul_inv, mul_inv]; ring
      dsimp only [c, T, R, S] at hshift_t hshift_tail hshift_r
      linear_combination hshift_t + hshift_tail - hshift_r

private lemma summable_norm_pow_sq_sub_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (r : ℝ)
    (hr : 0 ≤ r) : Summable fun n : ℕ ↦ q ^ (n ^ 2 - n) * r ^ n := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ q ^ (2 * n) * r) Filter.atTop (nhds 0) := by
    simpa [pow_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hq0 2)
      (pow_lt_one₀ hq0 hq two_ne_zero)).mul_const r
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    Filter.eventually_ge_atTop 1] with n hn _
  have hnn : 0 ≤ q ^ (n ^ 2 - n) * r ^ n := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn, sq_sub_succ, pow_add,
    pow_succ]
  exact (show q ^ (n ^ 2 - n) * q ^ (2 * n) * (r ^ n * r) =
    (q ^ (2 * n) * r) * (q ^ (n ^ 2 - n) * r ^ n) by ring) ▸ mul_le_mul_of_nonneg_right hn.le hnn

private lemma norm_rogersFine_core_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (α : 𝕜)
    {β q w : 𝕜} (hq : ‖q‖ < 1) (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) (hwk : ∀ k : ℕ, w * q ^ k ≠ 1)
    (n m : ℕ) :
    ‖qPochhammer α q n * qPochhammer (α * w * q / β) q n * β ^ n * w ^ n * q ^ (n ^ 2 - n) /
        (qPochhammer β q n * qPochhammer w q m)‖ ≤
      (Real.exp (‖α‖ / (1 - ‖q‖)) * Real.exp (‖α * w * q / β‖ / (1 - ‖q‖)) *
        (((1 + ‖β‖) * Real.exp (‖β‖ / (1 - ‖q‖)) / ‖qPochhammerInf β q‖) *
          ((1 + ‖w‖) * Real.exp (‖w‖ / (1 - ‖q‖)) / ‖qPochhammerInf w q‖))) *
        (‖q‖ ^ (n ^ 2 - n) * (‖β‖ * ‖w‖) ^ n) := by
  have := norm_qPochhammer_le_exp α hq n; have := norm_qPochhammer_le_exp (α * w * q / β) hq n
  have := norm_inv_qPochhammer_le hq hβ n; have := norm_inv_qPochhammer_le hq hwk m
  rw [div_eq_mul_inv _ (qPochhammer β q n * qPochhammer w q m), mul_inv, norm_mul, norm_mul,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  exact (show _ ≤ Real.exp (‖α‖ / (1 - ‖q‖)) * Real.exp (‖α * w * q / β‖ / (1 - ‖q‖)) * ‖β‖ ^ n *
      ‖w‖ ^ n * ‖q‖ ^ (n ^ 2 - n) *
      (((1 + ‖β‖) * Real.exp (‖β‖ / (1 - ‖q‖)) / ‖qPochhammerInf β q‖) *
        ((1 + ‖w‖) * Real.exp (‖w‖ / (1 - ‖q‖)) / ‖qPochhammerInf w q‖)) by gcongr).trans_eq
    (by rw [mul_pow]; ring)

/-- Absolute summability of the Rogers--Fine right-hand side series. -/
private theorem summable_norm_rogersFine_rhs {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (α : 𝕜)
    {β q w : 𝕜} (hq : ‖q‖ < 1) (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) (hwk : ∀ k : ℕ, w * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦
      ‖(TauCeti.qPochhammer α q n * TauCeti.qPochhammer (α * w * q / β) q n *
          β ^ n * w ^ n * q ^ (n ^ 2 - n) * (1 - α * w * q ^ (2 * n))) /
        (TauCeti.qPochhammer β q n * TauCeti.qPochhammer w q (n + 1))‖ := by
  let C := Real.exp (‖α‖ / (1 - ‖q‖)) * Real.exp (‖α * w * q / β‖ / (1 - ‖q‖)) *
    (((1 + ‖β‖) * Real.exp (‖β‖ / (1 - ‖q‖)) / ‖qPochhammerInf β q‖) *
      ((1 + ‖w‖) * Real.exp (‖w‖ / (1 - ‖q‖)) / ‖qPochhammerInf w q‖)) * (1 + ‖α * w‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_norm_pow_sq_sub_mul_pow (norm_nonneg q) hq (‖β‖ * ‖w‖) (by positivity)).mul_left C)
  have h3 : ‖1 - α * w * q ^ (2 * n)‖ ≤ 1 + ‖α * w‖ := (norm_sub_le (1 : 𝕜) _).trans
    (by rw [norm_one]; linarith [norm_mul_pow_le' hq (α * w) (2 * n)])
  rw [mul_div_right_comm, norm_mul]
  exact (mul_le_mul (norm_rogersFine_core_le α hq hβ hwk n (n + 1)) h3 (norm_nonneg _)
    (by positivity)).trans_eq (by dsimp only [C]; ring)

private lemma rf_rem_tendsto {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (α : 𝕜) {β q w : 𝕜}
    (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) (k : ℕ) :
    Filter.Tendsto (fun M : ℕ ↦
        (qPochhammer α q (k + M + 1) * qPochhammer (α * w * q / β) q k *
            β ^ k * w ^ (k + M + 1) * q ^ (k ^ 2 + k * M) *
            (1 - α * w * q ^ (2 * k + M + 1))) /
          (qPochhammer β q (k + M + 1) * qPochhammer w q (k + 1)))
      Filter.atTop (nhds 0) := by
  let Cβ := (1 + ‖β‖) * Real.exp (‖β‖ / (1 - ‖q‖)) / ‖qPochhammerInf β q‖
  let Ck := Real.exp (‖α‖ / (1 - ‖q‖)) * ‖qPochhammer (α * w * q / β) q k‖ * ‖β‖ ^ k *
    ‖w‖ ^ (k + 1) * (1 + ‖α * w‖) * (Cβ * ‖(qPochhammer w q (k + 1))⁻¹‖)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) hw).const_mul Ck))
  rw [sub_zero, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  have := norm_qPochhammer_le_exp α hq (k + M + 1)
  have := norm_inv_qPochhammer_le hq hβ (k + M + 1)
  have : ‖q‖ ^ (k ^ 2 + k * M) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have : ‖1 - α * w * q ^ (2 * k + M + 1)‖ ≤ 1 + ‖α * w‖ := (norm_sub_le (1 : 𝕜) _).trans
    (by rw [norm_one]; linarith [norm_mul_pow_le' hq (α * w) (2 * k + M + 1)])
  rw [show ‖w‖ ^ (k + M + 1) = ‖w‖ ^ (k + 1) * ‖w‖ ^ M by
    rw [show k + M + 1 = (k + 1) + M by omega, pow_add]]
  exact (show _ ≤ Real.exp (‖α‖ / (1 - ‖q‖)) * ‖qPochhammer (α * w * q / β) q k‖ * ‖β‖ ^ k *
    (‖w‖ ^ (k + 1) * ‖w‖ ^ M) * 1 * (1 + ‖α * w‖) * (Cβ * ‖(qPochhammer w q (k + 1))⁻¹‖) by
      gcongr).trans_eq (by dsimp only [Ck]; ring)

private lemma rf_shiftedSum_bdd {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (α : 𝕜) {β q w : 𝕜}
    (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    ∃ M₀ : ℕ, ∃ B : ℝ, ∀ N ≥ M₀, ‖∑' n : ℕ, qPochhammer (α * q ^ N) q n /
        qPochhammer (β * q ^ N) q n * (w * q ^ N) ^ n‖ ≤ B := by
  have htend1 : Filter.Tendsto (fun N : ℕ ↦ qPochhammerInf (β * q ^ N) q) Filter.atTop (nhds 1) :=
    TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq
      (by simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq))
  have hev : ∀ᶠ N : ℕ in Filter.atTop, (1 / 2 : ℝ) ≤ ‖qPochhammerInf (β * q ^ N) q‖ := by
    filter_upwards [htend1.eventually
      (Metric.ball_mem_nhds (1 : 𝕜) (by norm_num : (0 : ℝ) < 1 / 2))] with N hN
    rw [dist_eq_norm] at hN; have := norm_le_norm_sub_add (1 : 𝕜) (qPochhammerInf (β * q ^ N) q)
    rw [norm_one, norm_sub_rev] at this; linarith
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  let Cnum := Real.exp (‖α‖ / (1 - ‖q‖)) * (2 * (1 + ‖β‖) * Real.exp (‖β‖ / (1 - ‖q‖)))
  refine ⟨M₀, Cnum * (1 - ‖w‖)⁻¹, fun N hN ↦ ?_⟩
  have hsum_N := summable_norm_one_qPochhammer_mul_pow (α * q ^ N) hq
    (norm_mul_pow_lt_one' hq hw N) (fun k ↦ by rw [mul_assoc, ← pow_add]; exact hβ (N + k))
  refine (norm_tsum_le_tsum_norm hsum_N).trans ((hsum_N.tsum_le_tsum (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left Cnum)).trans_eq (by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hw]))
  have := norm_qPochhammer_mul_pow_le_exp (a := α) hq N n
  have := norm_inv_qPochhammer_shift_le hq hβ N n (hM₀ N hN)
  have : ‖(w * q ^ N) ^ n‖ ≤ ‖w‖ ^ n := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_mul_pow_le' hq w N) n
  rw [norm_mul, div_eq_mul_inv, norm_mul]; dsimp only [Cnum]; gcongr

/-- Rogers--Fine identity (`HasSum` form) over any complete normed field `𝕜`. -/
private theorem hasSum_rogersFine {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {α β q w : 𝕜}
    (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) (hβ0 : β ≠ 0) (hβ : ∀ k : ℕ, β * q ^ k ≠ 1)
    (hwk : ∀ k : ℕ, w * q ^ k ≠ 1) :
    HasSum
      (fun n : ℕ ↦
        (TauCeti.qPochhammer α q n * TauCeti.qPochhammer (α * w * q / β) q n *
            β ^ n * w ^ n * q ^ (n ^ 2 - n) * (1 - α * w * q ^ (2 * n))) /
          (TauCeti.qPochhammer β q n * TauCeti.qPochhammer w q (n + 1)))
      (∑' n : ℕ, TauCeti.qPochhammer α q n / TauCeti.qPochhammer β q n * w ^ n) := by
  let lhsSum := ∑' n : ℕ, qPochhammer α q n / qPochhammer β q n * w ^ n
  let rhsTerm : ℕ → 𝕜 := fun n ↦
    (qPochhammer α q n * qPochhammer (α * w * q / β) q n * β ^ n * w ^ n * q ^ (n ^ 2 - n) *
      (1 - α * w * q ^ (2 * n))) / (qPochhammer β q n * qPochhammer w q (n + 1))
  let tailFac : ℕ → 𝕜 := fun N ↦ qPochhammer α q N * qPochhammer (α * w * q / β) q N *
    β ^ N * w ^ N * q ^ (N ^ 2 - N) / (qPochhammer β q N * qPochhammer w q N)
  let shiftedSum : ℕ → 𝕜 := fun N ↦
    ∑' n : ℕ, qPochhammer (α * q ^ N) q n / qPochhammer (β * q ^ N) q n * (w * q ^ N) ^ n
  have hN_eq : ∀ N : ℕ, lhsSum = (∑ k ∈ Finset.range N, rhsTerm k) + tailFac N * shiftedSum N :=
    fun N ↦ by
    have hL_tend := ((summable_norm_one_qPochhammer_mul_pow α hq hw hβ).of_norm.hasSum
      |>.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    have hS_tend := ((summable_norm_one_qPochhammer_mul_pow (α * q ^ N) hq
      (norm_mul_pow_lt_one' hq hw N) fun k ↦ by
        rw [mul_assoc, ← pow_add]; exact hβ (N + k)).of_norm.hasSum.tendsto_sum_nat).comp
      (Filter.tendsto_add_atTop_nat 1)
    have hrem_sum : Filter.Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range N,
        (qPochhammer α q (k + M + 1) * qPochhammer (α * w * q / β) q k * β ^ k *
            w ^ (k + M + 1) * q ^ (k ^ 2 + k * M) * (1 - α * w * q ^ (2 * k + M + 1))) /
          (qPochhammer β q (k + M + 1) * qPochhammer w q (k + 1))) Filter.atTop (nhds 0) := by
      simpa using tendsto_finsetSum (Finset.range N) fun k _ ↦ rf_rem_tendsto α hq hw hβ k
    have hR_tend := ((tendsto_const_nhds (x := ∑ k ∈ Finset.range N, rhsTerm k)).add
      (hS_tend.const_mul (tailFac N))).sub hrem_sum
    rw [sub_zero] at hR_tend; exact tendsto_nhds_unique hL_tend (hR_tend.congr fun M ↦
      (rogersFine_iter α β q w N M hβ0 (qPochhammer_ne_zero_of_forall hβ (N + M + 1))
        (qPochhammer_ne_zero_of_forall hwk N)).symm)
  have htail_zero : Filter.Tendsto tailFac Filter.atTop (nhds 0) := by
    let C := Real.exp (‖α‖ / (1 - ‖q‖)) * Real.exp (‖α * w * q / β‖ / (1 - ‖q‖)) *
      (((1 + ‖β‖) * Real.exp (‖β‖ / (1 - ‖q‖)) / ‖qPochhammerInf β q‖) *
        ((1 + ‖w‖) * Real.exp (‖w‖ / (1 - ‖q‖)) / ‖qPochhammerInf w q‖))
    have hbd : ∀ N : ℕ, ‖tailFac N - 0‖ ≤ C * (‖q‖ ^ (N ^ 2 - N) * (‖β‖ * ‖w‖) ^ N) :=
      fun N ↦ by simpa only [sub_zero] using norm_rogersFine_core_le α hq hβ hwk N N
    have hlimC : Filter.Tendsto (fun N : ℕ ↦ C * (‖q‖ ^ (N ^ 2 - N) * (‖β‖ * ‖w‖) ^ N))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using ((summable_norm_pow_sq_sub_mul_pow (norm_nonneg q) hq
        (‖β‖ * ‖w‖) (by positivity)).tendsto_atTop_zero).const_mul C
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbd hlimC)
  obtain ⟨M₀, B, hB⟩ := rf_shiftedSum_bdd α hq hw hβ
  have hprod_zero : Filter.Tendsto (fun N ↦ tailFac N * shiftedSum N) Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (g := fun N ↦ ‖tailFac N‖ * max B 0)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨M₀, fun N hN ↦ by
        rw [sub_zero, norm_mul]
        exact mul_le_mul_of_nonneg_left ((hB N hN).trans (le_max_left B 0)) (norm_nonneg _)⟩)
      (by simpa using htail_zero.norm.mul_const (max B 0)))
  refine (hasSum_iff_tendsto_nat_of_summable_norm
    (summable_norm_rogersFine_rhs α hq hβ hwk)).mpr ?_
  rw [show (fun N ↦ ∑ k ∈ Finset.range N, rhsTerm k) = fun N ↦ lhsSum - tailFac N * shiftedSum N
    from funext fun N ↦ by rw [hN_eq N, add_sub_cancel_right]]
  simpa using tendsto_const_nhds.sub hprod_zero

/-- Rogers--Fine identity (`tsum` form) over any complete normed field `𝕜`. -/
theorem tsum_rogersFine' {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {α β q w : 𝕜}
    (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) (hβ0 : β ≠ 0) (hβ : ∀ k : ℕ, β * q ^ k ≠ 1)
    (hwk : ∀ k : ℕ, w * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer α q n / TauCeti.qPochhammer β q n * w ^ n) = ∑' n : ℕ,
      (TauCeti.qPochhammer α q n * TauCeti.qPochhammer (α * w * q / β) q n * β ^ n * w ^ n *
          q ^ (n ^ 2 - n) * (1 - α * w * q ^ (2 * n))) /
        (TauCeti.qPochhammer β q n * TauCeti.qPochhammer w q (n + 1)) :=
  (hasSum_rogersFine hq hw hβ0 hβ hwk).tsum_eq.symm

end RogersFine

/-! ### Andrews's (1981) partial-theta transformation -/

section AndrewsPartialTheta

/-- Finite $q$-binomial reversal identity over any field `K`: for $(q; q)_j \ne 0$ and
$(C; q)_{j + 1} \ne 0$. -/
theorem sum_qPochhammer_mul_inv_eq {K : Type*} [Field K] (a C q : K) (j : ℕ)
    (hqj : TauCeti.qPochhammer q q j ≠ 0) (hCj : TauCeti.qPochhammer C q (j + 1) ≠ 0) :
    (∑ k ∈ Finset.range (j + 1),
        TauCeti.qPochhammer C q k / TauCeti.qPochhammer q q k * (-a) ^ k) /
        TauCeti.qPochhammer C q (j + 1) = ∑ n ∈ Finset.range (j + 1),
      TauCeti.qPochhammer (-a * C) q n / TauCeti.qPochhammer C q (n + 1) *
        ((-a) ^ (j - n) / TauCeti.qPochhammer q q (j - n)) := by
  by_cases hC0 : C = 0
  · subst hC0; simp only [TauCeti.qPochhammer_zero_left, mul_zero, one_div, div_one]
    rw [← Finset.sum_range_reflect (fun k ↦ (qPochhammer q q k)⁻¹ * (-a) ^ k) (j + 1)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [show j + 1 - 1 - n = j - n by have := Nat.le_of_lt_succ (Finset.mem_range.mp hn); omega,
      div_eq_mul_inv]; ring
  · by_cases hq0 : q = 0
    · subst hq0; have h1C := left_ne_zero_of_mul (TauCeti.qPochhammer_succ_left C 0 j ▸ hCj)
      simp only [TauCeti.qPochhammer_zero_left, div_one, TauCeti.qPochhammer_zero_right_succ]
      rw [div_eq_iff h1C, Finset.sum_mul, show (∑ k ∈ Finset.range (j + 1),
            qPochhammer C 0 k * (-a) ^ k) = 1 + (1 - C) * ∑ k ∈ Finset.range j, (-a) ^ (k + 1) by
          rw [Finset.sum_range_succ' _ j, Finset.mul_sum, add_comm]
          simp [TauCeti.qPochhammer_zero_right_succ],
        show (∑ n ∈ Finset.range (j + 1), qPochhammer (-a * C) 0 n / (1 - C) * (-a) ^ (j - n) *
            (1 - C)) = (-a) ^ j + (1 + a * C) * ∑ k ∈ Finset.range j, (-a) ^ k by
          rw [Finset.sum_range_succ' _ j, add_comm, TauCeti.qPochhammer_zero, one_div,
            Nat.sub_zero, show (1 - C)⁻¹ * (-a) ^ j * (1 - C) = (-a) ^ j by field_simp [h1C],
            Finset.mul_sum, ← Finset.sum_range_reflect _ j]
          refine congrArg ((-a) ^ j + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
          have hkj := Finset.mem_range.mp hk
          rw [TauCeti.qPochhammer_zero_right_succ, show j - (j - 1 - k + 1) = k by omega]
          field_simp [h1C]; ring]
      have hgeom : (1 + a) * ∑ k ∈ Finset.range j, (-a) ^ k = 1 - (-a) ^ j := by
        rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ ↦ by rw [pow_succ']; ring :
            ∀ k ∈ Finset.range j, (1 + a) * (-a) ^ k = (-a) ^ k - (-a) ^ (k + 1)),
          Finset.sum_range_sub' (fun k ↦ (-a) ^ k) j, pow_zero]
      have hshift : 1 + ∑ k ∈ Finset.range j, (-a) ^ (k + 1) =
          (∑ k ∈ Finset.range j, (-a) ^ k) + (-a) ^ j := by
        rw [← Finset.sum_range_succ (fun k ↦ (-a) ^ k) j,
          Finset.sum_range_succ' (fun k ↦ (-a) ^ k) j, pow_zero, add_comm]
      linear_combination (1 - C) * hshift - C * hgeom
    · let G : ℕ → ℕ → K := fun r s ↦ (-1 : K) ^ s * q ^ s.choose 2 * QAnalogue.qBinom q (r + s) s
        * C ^ s / (qPochhammer C q (r + s + 1) * qPochhammer q q (j - (r + s))) * (-a) ^ (j - r)
      have hLHS : (∑ n ∈ Finset.range (j + 1), qPochhammer (-a * C) q n / qPochhammer C q (n + 1)
            * ((-a) ^ (j - n) / qPochhammer q q (j - n))) =
          ∑ n ∈ Finset.range (j + 1), ∑ r ∈ Finset.range (n + 1), G r (n - r) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnj := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
        rw [qPochhammer_eq_sum_qBinom (-a * C) q n, ← Finset.sum_range_reflect _ (n + 1),
          Finset.sum_div, Finset.sum_mul]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrn := Nat.le_of_lt_succ (Finset.mem_range.mp hr); dsimp only [G]
        rw [show n + 1 - 1 - r = n - r by omega, Nat.add_sub_of_le hrn, mul_pow,
          show (-a) ^ (j - r) = (-a) ^ (n - r) * (-a) ^ (j - n) by
            rw [← pow_add, show n - r + (j - n) = j - r by omega]]; ring
      have hRHS : (∑ r ∈ Finset.range (j + 1), ∑ s ∈ Finset.range (j - r + 1), G r s) =
          ∑ r ∈ Finset.range (j + 1), qPochhammer C q (j - r) /
            (qPochhammer q q (j - r) * qPochhammer C q (j + 1)) * (-a) ^ (j - r) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrj := Nat.le_of_lt_succ (Finset.mem_range.mp hr); set M := j - r
        have hqM := qPochhammer_ne_zero_of_le' (Nat.sub_le j r) hqj
        have hC_split : qPochhammer C q (j + 1) =
            qPochhammer C q (r + 1) * qPochhammer (C * q ^ (r + 1)) q M := by
          rw [← TauCeti.qPochhammer_add, show r + 1 + M = j + 1 by omega]
        have hCM := right_ne_zero_of_mul (hC_split ▸ hCj)
        have hCr1 := qPochhammer_ne_zero_of_le' (by omega : r + 1 ≤ j + 1) hCj
        have hchu := sum_qChuVandermonde (K := K) hq0 (pow_ne_zero (r + 1) hq0) hqM hCM
        rw [show (C * q ^ (r + 1)) / q ^ (r + 1) = C by field_simp [pow_ne_zero (r + 1) hq0],
          show (C * q ^ (r + 1)) * q ^ M / q ^ (r + 1) = C * q ^ M by
            field_simp [pow_ne_zero (r + 1) hq0]] at hchu
        rw [Finset.sum_congr rfl (fun s hs ↦ by
          have hsM := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
          have hqr := qPochhammer_ne_zero_of_le' hrj hqj
          have hqs := qPochhammer_ne_zero_of_le' (hsM.trans (Nat.sub_le j r)) hqj
          have hqMs := qPochhammer_ne_zero_of_le' ((Nat.sub_le M s).trans (Nat.sub_le j r)) hqj
          dsimp only [G]; rw [qBinom_eq_qPochhammer_div (Nat.le_add_left s r) hqs
              (by rw [Nat.add_sub_cancel]; exact hqr), Nat.add_sub_cancel r s,
            show j - (r + s) = M - s by omega, qPochhammer_inv_pow_eq hq0 hsM hqMs,
            show qPochhammer q q (r + s) = qPochhammer q q r * qPochhammer (q ^ (r + 1)) q s by
              rw [TauCeti.qPochhammer_add, pow_succ'], show qPochhammer C q (r + s + 1) =
              qPochhammer C q (r + 1) * qPochhammer (C * q ^ (r + 1)) q s by
              rw [← TauCeti.qPochhammer_add, show r + 1 + s = r + s + 1 by omega],
            mul_pow, ← pow_mul]
          set QCs := qPochhammer (C * q ^ (r + 1)) q s
          have hQCs : QCs ≠ 0 := qPochhammer_ne_zero_of_le' hsM hCM
          set QqM : K := qPochhammer q q M; have hQqM : QqM ≠ 0 := hqM
          field_simp [hCr1, hQCs, hQqM, hqMs, hqs, hqr, pow_ne_zero (M * s) hq0]; ring :
          ∀ s ∈ Finset.range (M + 1), G r s =
            ((-a) ^ M / (qPochhammer C q (r + 1) * qPochhammer q q M)) *
              (qPochhammer ((q ^ M)⁻¹) q s * qPochhammer (q ^ (r + 1)) q s /
                (qPochhammer q q s * qPochhammer (C * q ^ (r + 1)) q s) * (C * q ^ M) ^ s)),
          ← Finset.mul_sum, hchu, hC_split]
        set QCM := qPochhammer (C * q ^ (r + 1)) q M; have hQCM : QCM ≠ 0 := hCM
        dsimp only [M]; field_simp [hCr1, hQCM, hqM]
      rw [hLHS, sum_range_sum_range_sub j G, hRHS, Finset.sum_div,
        ← Finset.sum_range_reflect _ (j + 1)]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show j + 1 - 1 - k = j - k by have := Nat.le_of_lt_succ (Finset.mem_range.mp hk); omega]
      ring

private lemma andrews_G_step {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (B a q z : 𝕜)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (haq : ∀ k : ℕ, -a * q * q ^ k ≠ 1) :
    (a + B * z) * (∑' n : ℕ, qPochhammer B q n / qPochhammer (-a * q) q n * (z * q) ^ n) =
      (1 + a) - (1 - z) * (∑' n : ℕ, qPochhammer B q n / qPochhammer (-a * q) q n * z ^ n) := by
  have hs1 := (summable_norm_one_qPochhammer_mul_pow B hq hz haq).of_norm
  have hzq : ‖z * q‖ < 1 := by simpa only [pow_one] using norm_mul_pow_lt_one' hq hz 1
  have hs2 := (summable_norm_one_qPochhammer_mul_pow B hq hzq haq).of_norm
  have hsplit : (∑' n : ℕ, qPochhammer B q n / qPochhammer (-a * q) q n * z ^ n) +
      a * (∑' n : ℕ, qPochhammer B q n / qPochhammer (-a * q) q n * (z * q) ^ n) = (1 + a) +
        ∑' m : ℕ, (qPochhammer B q (m + 1) / qPochhammer (-a * q) q (m + 1) * z ^ (m + 1) + a *
          (qPochhammer B q (m + 1) / qPochhammer (-a * q) q (m + 1) * (z * q) ^ (m + 1))) := by
    rw [← tsum_mul_left, ← hs1.tsum_add (hs2.mul_left a),
      (hs1.add (hs2.mul_left a)).tsum_eq_zero_add]; simp
  rw [show (∑' m : ℕ, (qPochhammer B q (m + 1) / qPochhammer (-a * q) q (m + 1) * z ^ (m + 1) +
        a * (qPochhammer B q (m + 1) / qPochhammer (-a * q) q (m + 1) * (z * q) ^ (m + 1)))) =
      z * (∑' n : ℕ, qPochhammer B q n / qPochhammer (-a * q) q n * z ^ n) -
        B * z * (∑' n : ℕ, qPochhammer B q n / qPochhammer (-a * q) q n * (z * q) ^ n) by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left z).tsum_sub (hs2.mul_left (B * z))]
    refine tsum_congr fun m ↦ ?_
    have h1aqm : 1 + a * q ^ (m + 1) ≠ 0 := fun hz0 ↦ haq m (by
      rw [show -a * q * q ^ m = -(a * q ^ (m + 1)) by rw [pow_succ']; ring]
      linear_combination -hz0)
    rw [TauCeti.qPochhammer_succ B q m, show qPochhammer (-a * q) q (m + 1) =
        qPochhammer (-a * q) q m * (1 + a * q ^ (m + 1)) by
      rw [TauCeti.qPochhammer_succ, neg_mul, neg_mul, sub_neg_eq_add, mul_assoc, ← pow_succ'],
      mul_pow, pow_succ' z m]; field_simp [h1aqm]; ring, ← add_sub_assoc] at hsplit
  linear_combination hsplit

private lemma andrews_G_pow_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a B q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha0 : a ≠ 0)
    (haq : ∀ k : ℕ, -a * q * q ^ k ≠ 1) (hBa : ∀ k : ℕ, -B / a * q ^ k ≠ 1) (j : ℕ) :
    (∑' n : ℕ, qPochhammer B q n / qPochhammer (-a * q) q n * (q ^ (j + 1)) ^ n) =
      qPochhammer q q j / ((-a) ^ j * qPochhammer (-B / a) q (j + 1)) *
        (-a⁻¹ * (qPochhammerInf B q / qPochhammerInf (-a * q) q) +
          (1 + a⁻¹) * ∑ k ∈ Finset.range (j + 1),
            qPochhammer (-B / a) q k / qPochhammer q q k * (-a) ^ k) := by
  let C := -B / a; let X := -a⁻¹ * (qPochhammerInf B q / qPochhammerInf (-a * q) q)
  let Y := 1 + a⁻¹; let H : ℕ → 𝕜 :=
    fun m ↦ ∑ k ∈ Finset.range (m + 1), qPochhammer C q k / qPochhammer q q k * (-a) ^ k
  have hC_all := qPochhammer_ne_zero_of_forall hBa
  have hq_all := qPochhammer_self_ne_zero_of_norm_lt_one hq
  have haq_inf := TauCeti.qPochhammerInf_ne_zero hq haq
  suffices h : ∀ m : ℕ, (∑' n : ℕ, qPochhammer B q n / qPochhammer (-a * q) q n *
      (q ^ (m + 1)) ^ n) = qPochhammer q q m / ((-a) ^ m * qPochhammer C q (m + 1)) *
    (X + Y * H m) from h j
  intro m; induction m with
  | zero =>
    have hasv := tsum_andrewsSubbaraoVidyasagar (a := B) (b := -a * q) (q := q) hq
      (mul_ne_zero (neg_ne_zero.mpr ha0) hq0) (fun h ↦ hBa 0 (by
        rw [pow_zero, mul_one, show B = -a from mul_right_cancel₀ hq0 h, neg_neg, div_self ha0]))
      haq_inf
    have hC1 : 1 - C ≠ 0 :=
      fun hz ↦ hBa 0 (by rw [pow_zero, mul_one]; exact (sub_eq_zero.mp hz).symm)
    rw [show (∑' n : ℕ, qPochhammer B q n / qPochhammer (-a * q) q n * (q ^ (0 + 1)) ^ n) =
        q * qPochhammerInf B q / (-a * q * qPochhammerInf (-a * q) q * (1 - C)) +
          (1 - q / (-a * q)) / (1 - C) by
        simpa only [zero_add, pow_one, show B * q / (-a * q) = C by
          dsimp only [C]; field_simp [ha0, hq0]] using hasv,
      show H 0 = 1 by simp [H], TauCeti.qPochhammer_zero, pow_zero, one_mul, mul_one,
      TauCeti.qPochhammer_one]; dsimp only [X, Y]; field_simp [ha0, hq0, haq_inf, hC1]; ring
  | succ m ih =>
    have hstep := andrews_G_step B a q (q ^ (m + 1)) hq
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)) haq
    rw [← pow_succ] at hstep
    have haB : a + B * q ^ (m + 1) ≠ 0 := fun hz0 ↦ hBa (m + 1) (by
      rw [show -B / a * q ^ (m + 1) = -(B * q ^ (m + 1)) / a by ring,
        eq_neg_of_add_eq_zero_right hz0, neg_neg, div_self ha0])
    have hdiv : (∑' n : ℕ, qPochhammer B q n / qPochhammer (-a * q) q n * (q ^ (m + 1 + 1)) ^ n) =
        ((1 + a) - (1 - q ^ (m + 1)) * (∑' n : ℕ, qPochhammer B q n /
          qPochhammer (-a * q) q n * (q ^ (m + 1)) ^ n)) / (a + B * q ^ (m + 1)) :=
      (eq_div_iff haB).mpr (by rw [mul_comm]; exact hstep)
    have hD1 : 1 - C * (q * q ^ m) ≠ 0 := by
      have h := right_ne_zero_of_mul (TauCeti.qPochhammer_succ C q (m + 1) ▸ hC_all (m + 2))
      rwa [pow_succ' q m] at h
    have hD2 := right_ne_zero_of_mul (TauCeti.qPochhammer_succ q q m ▸ hq_all (m + 1))
    rw [hdiv, ih, show H (m + 1) = H m + qPochhammer C q (m + 1) / qPochhammer q q (m + 1) *
        (-a) ^ (m + 1) from Finset.sum_range_succ _ (m + 1), TauCeti.qPochhammer_succ C q (m + 1),
      TauCeti.qPochhammer_succ q q m, show a + B * q ^ (m + 1) = a * (1 - C * q ^ (m + 1)) by
        dsimp only [C]; field_simp [ha0]; ring, pow_succ' (-a) m, pow_succ' q m]
    set PC := qPochhammer C q (m + 1); have hPC : PC ≠ 0 := hC_all (m + 1)
    set D1 := 1 - C * (q * q ^ m); have hD1' : D1 ≠ 0 := hD1
    dsimp only [Y]; field_simp [ha0, hPC, hD1', hq_all m, hD2,
      pow_ne_zero m (neg_ne_zero.mpr ha0)]; ring

private lemma andrews_core_ne_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a b A B q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha0 : a ≠ 0) (hA0 : A ≠ 0)
    (hAbq : ‖A * b * q‖ < 1) (hAbqa : ‖A * b * q / a‖ < 1)
    (haq : ∀ k : ℕ, -a * q * q ^ k ≠ 1) (hbq : ∀ k : ℕ, -b * q * q ^ k ≠ 1)
    (hBa : ∀ k : ℕ, -B / a * q ^ k ≠ 1) :
    (∑' n : ℕ, qPochhammer B q n * qPochhammer (-A * b * q) q n /
        (qPochhammer (-a * q) q n * qPochhammer (-b * q) q n) * q ^ n) =
      -(a⁻¹ * (qPochhammerInf B q * qPochhammerInf (-A * b * q) q) /
          (qPochhammerInf (-a * q) q * qPochhammerInf (-b * q) q)) *
        (∑' n : ℕ, qPochhammer A⁻¹ q n * (A * b * q / a) ^ n / qPochhammer (-B / a) q (n + 1)) +
      (1 + a⁻¹) * ∑' n : ℕ, qPochhammer B q n * qPochhammer A⁻¹ q n * (A * b * q / a) ^ n /
        (qPochhammer (-B / a) q (n + 1) * qPochhammer (-b * q) q n) := by
  let C := -B / a; let X := -a⁻¹ * (qPochhammerInf B q / qPochhammerInf (-a * q) q)
  let Y := 1 + a⁻¹; let pre := qPochhammerInf (-A * b * q) q / qPochhammerInf (-b * q) q
  have hC_all := qPochhammer_ne_zero_of_forall hBa
  have hq_all := qPochhammer_self_ne_zero_of_norm_lt_one hq
  have hbq_inf := TauCeti.qPochhammerInf_ne_zero hq hbq
  have hAbq_neg : ‖-A * b * q‖ < 1 := by simpa only [neg_mul, norm_neg] using hAbq
  have hAbq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hAbq_neg
  let F : ℕ → ℕ → 𝕜 := fun n j ↦ (qPochhammer B q n / qPochhammer (-a * q) q n * q ^ n) *
    (qPochhammer A⁻¹ q j / qPochhammer q q j * (-A * b * q) ^ j) * q ^ (n * j)
  have hF_sum : Summable (Function.uncurry F) := summable_uncurry_mul_qPow hq
    (summable_norm_one_qPochhammer_mul_pow B hq hq haq)
    (summable_norm_qBinomial_term A⁻¹ hq hAbq_neg)
  have hF_row : ∀ n : ℕ, pre * (∑' j : ℕ, F n j) = qPochhammer B q n *
      qPochhammer (-A * b * q) q n / (qPochhammer (-a * q) q n * qPochhammer (-b * q) q n) *
      q ^ n := fun n ↦ by
    have hzn := norm_mul_pow_lt_one' hq hAbq_neg n; dsimp only [pre]
    rw [show (fun j : ℕ ↦ F n j) = fun j ↦ (qPochhammer B q n / qPochhammer (-a * q) q n *
        q ^ n) * (qPochhammer A⁻¹ q j / qPochhammer q q j * (-A * b * q * q ^ n) ^ j) by
      ext j; dsimp only [F]; rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm n j]; ring,
      tsum_mul_left, tsum_qBinomial A⁻¹ hq hzn,
      show A⁻¹ * (-A * b * q * q ^ n) = (-b * q) * q ^ n by field_simp [hA0],
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-A * b * q) n,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-b * q) n]
    set I2 := qPochhammerInf (-b * q * q ^ n) q
    have hI2 : I2 ≠ 0 := qPochhammerInf_shift_ne_zero hq hbq_inf n
    set I1 := qPochhammerInf (-A * b * q * q ^ n) q
    have hI1 : I1 ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hzn
    set Qb := qPochhammer (-b * q) q n; have hQb : Qb ≠ 0 := qPochhammer_ne_zero_of_forall hbq n
    field_simp [hbq_inf, hI1, hI2, hQb, qPochhammer_ne_zero_of_forall haq n]
  let sum1_term : ℕ → 𝕜 := fun j ↦ qPochhammer A⁻¹ q j * (A * b * q / a) ^ j /
    qPochhammer C q (j + 1)
  let sum2_term : ℕ → ℕ → 𝕜 := fun n m ↦ (qPochhammer B q n * qPochhammer A⁻¹ q n *
    (A * b * q / a) ^ n / qPochhammer C q (n + 1)) * (qPochhammer (A⁻¹ * q ^ n) q m /
      qPochhammer q q m * (-A * b * q) ^ m)
  have hCq : ∀ k : ℕ, (C * q) * q ^ k ≠ 1 :=
    fun k ↦ by simpa only [mul_assoc, ← pow_succ'] using hBa (k + 1)
  have hsum1 : Summable sum1_term := by
    refine (((summable_norm_one_qPochhammer_mul_pow A⁻¹ hq hAbqa hCq).mul_left
      ‖(1 - C)⁻¹‖).congr fun j ↦ ?_).of_norm
    dsimp only [sum1_term]; rw [TauCeti.qPochhammer_succ_left C q j, ← norm_mul]
    congr 1; simp only [div_eq_mul_inv, mul_inv]; ring
  have hsum2_prod_norm : Summable fun p : ℕ × ℕ ↦ ‖sum2_term p.1 p.2‖ := by
    let B2 := Real.exp (‖A⁻¹‖ / (1 - ‖q‖)) *
      ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖)
    have hg1 : Summable fun n : ℕ ↦ ‖qPochhammer B q n * qPochhammer A⁻¹ q n *
        (A * b * q / a) ^ n / qPochhammer C q (n + 1)‖ := by
      refine ((summable_norm_two_qPochhammer_mul_pow B A⁻¹ (b₁ := C * q) (b₂ := 0) hq hAbqa hCq
        (by simp)).mul_left ‖(1 - C)⁻¹‖).congr fun n ↦ ?_
      rw [TauCeti.qPochhammer_succ_left C q n, TauCeti.qPochhammer_zero_left, mul_one, ← norm_mul]
      congr 1; simp only [div_eq_mul_inv, mul_inv]; ring
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (hg1.mul_of_nonneg ((summable_geometric_of_lt_one (norm_nonneg (-A * b * q))
        hAbq_neg).mul_left B2) (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity))
    dsimp only [sum2_term]
    rw [norm_mul, norm_mul, norm_div (qPochhammer (A⁻¹ * q ^ p.1) q p.2), norm_pow]
    have := norm_qPochhammer_mul_pow_le_exp (a := A⁻¹) hq p.1 p.2
    have := norm_inv_qPochhammer_le hq (mul_pow_ne_one_of_norm_lt_one hq hq) p.2
    rw [div_eq_mul_inv (‖qPochhammer (A⁻¹ * q ^ p.1) q p.2‖), ← norm_inv]
    exact (show _ ≤ ‖qPochhammer B q p.1 * qPochhammer A⁻¹ q p.1 * (A * b * q / a) ^ p.1 /
      qPochhammer C q (p.1 + 1)‖ * (B2 * ‖-A * b * q‖ ^ p.2) by dsimp only [B2]; gcongr)
  have hsum2_prod := hsum2_prod_norm.of_norm
  have hsum2_diag : Summable fun j : ℕ ↦ ∑ n ∈ Finset.range (j + 1), sum2_term n (j - n) :=
    (summable_sum_range_of_summable_prod (fun n m ↦ ‖sum2_term n m‖)
      hsum2_prod_norm).of_norm_bounded (fun j ↦ norm_sum_le _ _)
  have hsplit_j : ∀ j : ℕ, (∑' n : ℕ, F n j) =
      X * sum1_term j + Y * ∑ n ∈ Finset.range (j + 1), sum2_term n (j - n) := fun j ↦ by
    rw [show (fun n : ℕ ↦ F n j) = fun n ↦ (qPochhammer A⁻¹ q j / qPochhammer q q j *
        (-A * b * q) ^ j) * (qPochhammer B q n / qPochhammer (-a * q) q n * (q ^ (j + 1)) ^ n) by
      ext n; dsimp only [F]; rw [pow_succ', mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm j n]
      ring, tsum_mul_left, andrews_G_pow_eq hq hq0 ha0 haq hBa j]
    have ha_pow := pow_ne_zero j (neg_ne_zero.mpr ha0)
    have hA_pow : (-A * b * q) ^ j / (-a) ^ j = (A * b * q / a) ^ j := by
      rw [← div_pow]; congr 1; field_simp [ha0]
    have hH_eq := sum_qPochhammer_mul_inv_eq a C q j (hq_all j) (hC_all (j + 1))
    rw [show -a * C = B by dsimp only [C]; field_simp [ha0]] at hH_eq
    rw [mul_add, mul_add, show (qPochhammer A⁻¹ q j / qPochhammer q q j * (-A * b * q) ^ j) *
          (qPochhammer q q j / ((-a) ^ j * qPochhammer C q (j + 1)) * (Y *
            ∑ k ∈ Finset.range (j + 1), qPochhammer C q k / qPochhammer q q k * (-a) ^ k)) =
        Y * ∑ n ∈ Finset.range (j + 1), sum2_term n (j - n) by
      rw [show (qPochhammer A⁻¹ q j / qPochhammer q q j * (-A * b * q) ^ j) *
            (qPochhammer q q j / ((-a) ^ j * qPochhammer C q (j + 1)) * (Y *
              ∑ k ∈ Finset.range (j + 1), qPochhammer C q k / qPochhammer q q k * (-a) ^ k)) =
          Y * (qPochhammer A⁻¹ q j * (A * b * q / a) ^ j) *
            ((∑ k ∈ Finset.range (j + 1), qPochhammer C q k / qPochhammer q q k * (-a) ^ k) /
              qPochhammer C q (j + 1)) by
        rw [← hA_pow]; field_simp [hq_all j, hC_all (j + 1), ha_pow], hH_eq, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnj := Nat.le_of_lt_succ (Finset.mem_range.mp hn); dsimp only [sum2_term]
      rw [show qPochhammer A⁻¹ q j = qPochhammer A⁻¹ q n * qPochhammer (A⁻¹ * q ^ n) q (j - n) by
          rw [← TauCeti.qPochhammer_add, Nat.add_sub_of_le hnj],
        show (A * b * q / a) ^ j = (A * b * q / a) ^ n * (A * b * q / a) ^ (j - n) by
          rw [← pow_add, Nat.add_sub_of_le hnj],
        ← show (A * b * q / a) ^ (j - n) * (-a) ^ (j - n) = (-A * b * q) ^ (j - n) by
          rw [← mul_pow]; congr 1; field_simp [ha0]]; ring]
    dsimp only [sum1_term, X, C]; congr 1
    rw [← hA_pow]; field_simp [hq_all j, hC_all (j + 1), ha_pow]
  have hsum2_eval : (∑' j : ℕ, ∑ n ∈ Finset.range (j + 1), sum2_term n (j - n)) =
      (qPochhammerInf (-b * q) q / qPochhammerInf (-A * b * q) q) *
        ∑' n : ℕ, qPochhammer B q n * qPochhammer A⁻¹ q n * (A * b * q / a) ^ n /
          (qPochhammer C q (n + 1) * qPochhammer (-b * q) q n) := by
    rw [tsum_sum_range_eq_tsum_prod sum2_term hsum2_prod, hsum2_prod.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_; dsimp only [sum2_term]
    rw [tsum_mul_left, tsum_qBinomial (A⁻¹ * q ^ n) hq hAbq_neg,
      show (A⁻¹ * q ^ n) * (-A * b * q) = (-b * q) * q ^ n by field_simp [hA0],
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-b * q) n]
    set Qb := qPochhammer (-b * q) q n; have hQb : Qb ≠ 0 := qPochhammer_ne_zero_of_forall hbq n
    set Iab := qPochhammerInf (-A * b * q) q; have hIab : Iab ≠ 0 := hAbq_inf
    field_simp [hIab, hQb, hC_all (n + 1)]
  calc (∑' n : ℕ, qPochhammer B q n * qPochhammer (-A * b * q) q n /
          (qPochhammer (-a * q) q n * qPochhammer (-b * q) q n) * q ^ n)
      = pre * (∑' j : ℕ, ∑' n : ℕ, F n j) := by
        rw [← (tsum_congr hF_row), tsum_mul_left, hF_sum.tsum_comm.symm]
    _ = (pre * X) * (∑' j : ℕ, sum1_term j) +
          Y * (pre * (qPochhammerInf (-b * q) q / qPochhammerInf (-A * b * q) q)) *
            (∑' n : ℕ, qPochhammer B q n * qPochhammer A⁻¹ q n * (A * b * q / a) ^ n /
              (qPochhammer C q (n + 1) * qPochhammer (-b * q) q n)) := by
        rw [tsum_congr hsplit_j, (hsum1.mul_left X).tsum_add (hsum2_diag.mul_left Y),
          tsum_mul_left, tsum_mul_left, hsum2_eval]; ring
    _ = _ := by
        rw [show pre * (qPochhammerInf (-b * q) q / qPochhammerInf (-A * b * q) q) = 1 by
          dsimp only [pre]; set I1 := qPochhammerInf (-A * b * q) q; have hI1 : I1 ≠ 0 := hAbq_inf
          set I2 := qPochhammerInf (-b * q) q; have hI2 : I2 ≠ 0 := hbq_inf
          field_simp [hI1, hI2], mul_one]; congr 1; dsimp only [pre, X]; ring

/-- Andrews's (1981) partial-theta transformation (core identity without $\lVert b \rVert < 1$)
over any complete normed field `𝕜`. -/
theorem andrews_partialTheta_transform_core {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a b A B q : 𝕜} (hq : ‖q‖ < 1) (ha0 : a ≠ 0) (hA0 : A ≠ 0)
    (hAbq : ‖A * b * q‖ < 1) (hAbqa : ‖A * b * q / a‖ < 1)
    (haq : ∀ k : ℕ, -a * q * q ^ k ≠ 1) (hbq : ∀ k : ℕ, -b * q * q ^ k ≠ 1)
    (hBa : ∀ k : ℕ, -B / a * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer B q n * TauCeti.qPochhammer (-A * b * q) q n /
        (TauCeti.qPochhammer (-a * q) q n * TauCeti.qPochhammer (-b * q) q n) * q ^ n) =
      -(a⁻¹ * (TauCeti.qPochhammerInf B q * TauCeti.qPochhammerInf (-A * b * q) q) /
          (TauCeti.qPochhammerInf (-a * q) q * TauCeti.qPochhammerInf (-b * q) q)) *
        (∑' n : ℕ, TauCeti.qPochhammer A⁻¹ q n * (A * b * q / a) ^ n /
          TauCeti.qPochhammer (-B / a) q (n + 1)) + (1 + a⁻¹) * ∑' n : ℕ,
        TauCeti.qPochhammer B q n * TauCeti.qPochhammer A⁻¹ q n * (A * b * q / a) ^ n /
          (TauCeti.qPochhammer (-B / a) q (n + 1) * TauCeti.qPochhammer (-b * q) q n) := by
  by_cases hq0 : q = 0
  · subst hq0
    have haB0 : a + B ≠ 0 := fun hz0 ↦ hBa 0 (by
      rw [pow_zero, mul_one, show -B / a = 1 - (a + B) / a by field_simp [ha0]; ring, hz0,
        zero_div, sub_zero])
    rw [tsum_eq_single 0 (fun _ hn ↦ by simp [zero_pow hn]), tsum_eq_single 0 (fun _ hn ↦ by
        simp [zero_pow hn]), tsum_eq_single 0 (fun _ hn ↦ by simp [zero_pow hn])]
    simp only [TauCeti.qPochhammer_zero, pow_zero, mul_one, one_div, div_one, mul_zero,
      TauCeti.qPochhammerInf_zero_right, sub_zero, TauCeti.qPochhammer_zero_right_succ, neg_div,
      sub_neg_eq_add, show 1 + B / a = (a + B) / a by field_simp [ha0]]
    field_simp [ha0, haB0]; ring
  · exact andrews_core_ne_zero hq hq0 ha0 hA0 hAbq hAbqa haq hbq hBa

/-- Andrews's (1981) partial-theta transformation over any complete normed field `𝕜`. -/
theorem andrews_partialTheta_transform {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a b A B q : 𝕜} (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) (hAbq : ‖A * b * q‖ < 1)
    (hAbqa : ‖A * b * q / a‖ < 1) (ha0 : a ≠ 0) (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (haq : ∀ k : ℕ, -a * q * q ^ k ≠ 1) (hbq : ∀ k : ℕ, -b * q * q ^ k ≠ 1)
    (hBa : ∀ k : ℕ, -B / a * q ^ k ≠ 1) (hAbqa_inf : ∀ k : ℕ, A * b * q / a * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer B q n * TauCeti.qPochhammer (-A * b * q) q n /
        (TauCeti.qPochhammer (-a * q) q n * TauCeti.qPochhammer (-b * q) q n) * q ^ n) =
      -(a⁻¹ * (TauCeti.qPochhammerInf B q * TauCeti.qPochhammerInf (-A * b * q) q) /
          (TauCeti.qPochhammerInf (-a * q) q * TauCeti.qPochhammerInf (-b * q) q)) *
        (∑' n : ℕ, TauCeti.qPochhammer A⁻¹ q n * (A * b * q / a) ^ n /
          TauCeti.qPochhammer (-B / a) q (n + 1)) + (1 + b) * ∑' n : ℕ,
        TauCeti.qPochhammer (-a⁻¹) q (n + 1) * TauCeti.qPochhammer (-A * B * q / a) q n *
            (-b) ^ n / (TauCeti.qPochhammer (-B / a) q (n + 1) *
          TauCeti.qPochhammer (A * b * q / a) q (n + 1)) := by
  rw [andrews_partialTheta_transform_core hq ha0 hA0 hAbq hAbqa haq hbq hBa]; congr 1
  by_cases hq0 : q = 0
  · subst hq0; have hb_neg : ‖-b‖ < 1 := by simpa only [norm_neg] using hb
    have hb1 : 1 + b ≠ 0 := fun hz0 ↦ by
      rw [eq_neg_of_add_eq_zero_right hz0, norm_neg, norm_one] at hb; exact lt_irrefl 1 hb
    rw [show (∑' n : ℕ, qPochhammer (-a⁻¹) 0 (n + 1) * qPochhammer (-A * B * 0 / a) 0 n *
          (-b) ^ n / (qPochhammer (-B / a) 0 (n + 1) * qPochhammer (A * b * 0 / a) 0 (n + 1))) =
        ((1 + a⁻¹) / (1 + B / a)) * ∑' n : ℕ, (-b) ^ n by
      rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
      simp [TauCeti.qPochhammer_zero_left, TauCeti.qPochhammer_zero_right_succ,
        neg_div, sub_neg_eq_add]; ring, tsum_geometric_of_norm_lt_one hb_neg, sub_neg_eq_add,
      tsum_eq_single 0 (fun _ hn ↦ by simp [zero_pow hn])]
    simp [neg_div, sub_neg_eq_add]; field_simp [hb1]
  · by_cases hb0 : b = 0
    · subst hb0; rw [tsum_eq_single 0 (fun _ hn ↦ by simp [zero_pow hn]),
        tsum_eq_single 0 (fun _ hn ↦ by simp [zero_pow hn])]; simp [neg_div, sub_neg_eq_add]; ring
    · have hBa1 : 1 + B / a ≠ 0 :=
        fun hz0 ↦ hBa 0 (by rw [pow_zero, mul_one]; linear_combination -hz0)
      have hAbqa1 : 1 - A * b * q / a ≠ 0 :=
        fun hz0 ↦ hAbqa_inf 0 (by rw [pow_zero, mul_one]; exact (sub_eq_zero.mp hz0).symm)
      have hb_neg : ‖-b‖ < 1 := by simpa only [norm_neg] using hb
      have hhall := phi32_hall_transform (a₁ := B) (a₂ := A⁻¹) (a₃ := q) (b₁ := -B * q / a)
        (b₂ := -b * q) hq hB0 (inv_ne_zero hA0) hq0
        (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hB0) hq0) ha0)
        (mul_ne_zero (neg_ne_zero.mpr hb0) hq0) hq
        (by rw [show -b * q / q = -b by field_simp [hq0]]; exact hb_neg)
        (by rw [show (-B * q / a) * (-b * q) / (B * A⁻¹ * q) = A * b * q / a by
          field_simp [ha0, hA0, hB0, hq0]]; exact hAbqa)
        (fun k ↦ by rw [show (-B * q / a) * q ^ k = (-B / a) * q ^ (k + 1) by
          rw [pow_succ']; field_simp [ha0]]; exact hBa (k + 1)) hbq (fun k ↦ by
          rw [show (-B * q / a) * (-b * q) / (B * A⁻¹) * q ^ k = (A * b * q / a) * q ^ (k + 1) by
            rw [pow_succ']; field_simp [ha0, hA0, hB0]]; exact hAbqa_inf (k + 1))
      rw [show (-B * q / a) * (-b * q) / (B * A⁻¹ * q) = A * b * q / a by
          field_simp [ha0, hA0, hB0, hq0], show -b * q / q = -b by field_simp [hq0],
        show (-B * q / a) * (-b * q) / (B * A⁻¹) = A * b * q / a * q by
          field_simp [ha0, hA0, hB0], show (-B * q / a) / B = -a⁻¹ * q by field_simp [ha0, hB0],
        show (-B * q / a) / A⁻¹ = -A * B * q / a by field_simp [ha0, hA0]] at hhall
      have hsh1 := TauCeti.qPochhammerInf_eq_mul_shift hq (-b)
      rw [show 1 - (-b) = 1 + b by ring] at hsh1
      have hsh2 := TauCeti.qPochhammerInf_eq_mul_shift hq (A * b * q / a)
      rw [show (∑' n : ℕ, qPochhammer B q n * qPochhammer A⁻¹ q n * (A * b * q / a) ^ n /
            (qPochhammer (-B / a) q (n + 1) * qPochhammer (-b * q) q n)) =
          (1 + B / a)⁻¹ * phi32 B A⁻¹ q (-B * q / a) (-b * q) q (A * b * q / a) by
        rw [phi32_eq_tsum, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
        rw [TauCeti.qPochhammer_succ_left (-B / a) q n, show -B / a * q = -B * q / a by ring,
          show 1 - (-B / a) = 1 + B / a by ring]
        field_simp [hBa1, qPochhammer_self_ne_zero_of_norm_lt_one hq n], hhall,
        ← mul_assoc (1 + B / a)⁻¹, ← mul_assoc (1 + a⁻¹),
        show (1 + a⁻¹) * ((1 + B / a)⁻¹ * (qPochhammerInf (-b) q *
            qPochhammerInf (A * b * q / a * q) q / (qPochhammerInf (-b * q) q *
              qPochhammerInf (A * b * q / a) q))) =
          (1 + b) * ((1 + a⁻¹) / ((1 + B / a) * (1 - A * b * q / a))) by
        rw [hsh1, hsh2]; set X1 := qPochhammerInf (-b * q) q
        have hX1 : X1 ≠ 0 := TauCeti.qPochhammerInf_ne_zero hq hbq
        set X2 := qPochhammerInf (A * b * q / a * q) q
        have hX2 : X2 ≠ 0 := right_ne_zero_of_mul
          (hsh2 ▸ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hAbqa)
        field_simp [hBa1, hAbqa1, hX1, hX2], mul_assoc, phi32_eq_tsum, ← tsum_mul_left]
      congr 1; refine tsum_congr fun n ↦ ?_
      rw [TauCeti.qPochhammer_succ_left (-a⁻¹) q n, TauCeti.qPochhammer_succ_left (-B / a) q n,
        TauCeti.qPochhammer_succ_left (A * b * q / a) q n, show 1 - (-a⁻¹) = 1 + a⁻¹ by ring,
        show 1 - (-B / a) = 1 + B / a by ring, show -B / a * q = -B * q / a by ring]
      field_simp [hBa1, hAbqa1, qPochhammer_self_ne_zero_of_norm_lt_one hq n]

/-- Boundary $a = -1$ specialization of Andrews's (1981) partial-theta transformation over any
complete normed field `𝕜`. -/
theorem andrews_partialTheta_transform_neg_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {b A B q : 𝕜} (hq : ‖q‖ < 1) (hA0 : A ≠ 0) (hAbq : ‖A * b * q‖ < 1)
    (hbq : ∀ k : ℕ, -b * q * q ^ k ≠ 1) (hB : ∀ k : ℕ, B * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer B q n * TauCeti.qPochhammer (-A * b * q) q n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (-b * q) q n) * q ^ n) =
      ((TauCeti.qPochhammerInf B q * TauCeti.qPochhammerInf (-A * b * q) q) /
          (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-b * q) q)) * (∑' n : ℕ,
        TauCeti.qPochhammer A⁻¹ q n * (-A * b * q) ^ n / TauCeti.qPochhammer B q (n + 1)) := by
  simpa only [inv_neg, inv_one, neg_mul, neg_neg, one_mul, div_neg, div_one, neg_div,
    add_neg_cancel, zero_mul, add_zero] using andrews_partialTheta_transform_core (a := (-1 : 𝕜))
    hq (by norm_num) hA0 hAbq (by simpa only [div_neg, div_one, norm_neg] using hAbq)
    (fun k ↦ by rw [neg_neg, one_mul]; exact mul_pow_ne_one_of_norm_lt_one hq hq k)
    hbq (fun k ↦ by simpa only [div_neg, div_one, neg_neg] using hB k)

end AndrewsPartialTheta

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete convergent nonzero witness for the Rogers--Fine identity on `ℝ`. -/
theorem tsum_rogersFine_witness :
    (∑' n : ℕ, TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 2) n /
        TauCeti.qPochhammer (1 / 8) (1 / 2) n * (1 / 2 : ℝ) ^ n) = (∑' n : ℕ,
      (TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 2) n *
          TauCeti.qPochhammer ((1 / 4 : ℝ) * (1 / 2) * (1 / 2) / (1 / 8)) (1 / 2) n *
          (1 / 8 : ℝ) ^ n * (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n ^ 2 - n) *
          (1 - (1 / 4 : ℝ) * (1 / 2) * (1 / 2 : ℝ) ^ (2 * n))) /
        (TauCeti.qPochhammer (1 / 8 : ℝ) (1 / 2) n * TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2)
          (n + 1))) ∧ (∑' n : ℕ, TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 2) n /
        TauCeti.qPochhammer (1 / 8) (1 / 2) n * (1 / 2 : ℝ) ^ n) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hβ := mul_pow_ne_one_of_norm_lt_one hq (by norm_num : ‖(1 / 8 : ℝ)‖ < 1)
  have hpos : ∀ a : ℝ, a < 1 → ∀ k, 0 < qPochhammer a (1 / 2) k :=
    fun a ha k ↦ TauCeti.qPochhammer_pos ha (by norm_num) (by norm_num) k
  refine ⟨tsum_rogersFine' (α := (1 / 4 : ℝ)) (β := 1 / 8) (q := 1 / 2) (w := 1 / 2) hq hq
    (by norm_num) hβ (mul_pow_ne_one_of_norm_lt_one hq hq), ?_⟩
  have hge1 := ((summable_norm_one_qPochhammer_mul_pow (1 / 4 : ℝ) hq hq hβ).of_norm).le_tsum 0
    fun k _ ↦ mul_nonneg (div_nonneg (hpos _ (by norm_num) k).le (hpos _ (by norm_num) k).le)
      (pow_nonneg (by norm_num) k)
  simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one] at hge1; linarith

/-- Concrete convergent nonzero witness for Andrews's (1981) partial-theta transformation on
`ℝ`. -/
theorem andrews_partialTheta_witness :
    (∑' n : ℕ, TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) n *
        TauCeti.qPochhammer (-(1 / 2 : ℝ) * (1 / 4) * (1 / 4)) (1 / 4) n /
        (TauCeti.qPochhammer (-(1 / 2 : ℝ) * (1 / 4)) (1 / 4) n *
          TauCeti.qPochhammer (-(1 / 4 : ℝ) * (1 / 4)) (1 / 4) n) * (1 / 4 : ℝ) ^ n) =
      -((1 / 2 : ℝ)⁻¹ * (TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) *
            TauCeti.qPochhammerInf (-(1 / 2 : ℝ) * (1 / 4) * (1 / 4)) (1 / 4)) /
          (TauCeti.qPochhammerInf (-(1 / 2 : ℝ) * (1 / 4)) (1 / 4) *
            TauCeti.qPochhammerInf (-(1 / 4 : ℝ) * (1 / 4)) (1 / 4))) *
        (∑' n : ℕ, TauCeti.qPochhammer (1 / 2 : ℝ)⁻¹ (1 / 4) n *
            ((1 / 2 : ℝ) * (1 / 4) * (1 / 4) / (1 / 2)) ^ n /
            TauCeti.qPochhammer (-(1 / 4 : ℝ) / (1 / 2)) (1 / 4) (n + 1)) +
      (1 + (1 / 4 : ℝ)) * ∑' n : ℕ, TauCeti.qPochhammer (-(1 / 2 : ℝ)⁻¹) (1 / 4) (n + 1) *
          TauCeti.qPochhammer (-(1 / 2 : ℝ) * (1 / 4) * (1 / 4) / (1 / 2)) (1 / 4) n *
          (-(1 / 4 : ℝ)) ^ n / (TauCeti.qPochhammer (-(1 / 4 : ℝ) / (1 / 2)) (1 / 4) (n + 1) *
        TauCeti.qPochhammer ((1 / 2 : ℝ) * (1 / 4) * (1 / 4) / (1 / 2)) (1 / 4) (n + 1)) ∧
      (∑' n : ℕ, TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) n *
        TauCeti.qPochhammer (-(1 / 2 : ℝ) * (1 / 4) * (1 / 4)) (1 / 4) n /
        (TauCeti.qPochhammer (-(1 / 2 : ℝ) * (1 / 4)) (1 / 4) n *
          TauCeti.qPochhammer (-(1 / 4 : ℝ) * (1 / 4)) (1 / 4) n) * (1 / 4 : ℝ) ^ n) ≠ 0 := by
  have hq : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
  have haq := mul_pow_ne_one_of_norm_lt_one hq (by norm_num : ‖-(1 / 2 : ℝ) * (1 / 4)‖ < 1)
  have hbq := mul_pow_ne_one_of_norm_lt_one hq (by norm_num : ‖-(1 / 4 : ℝ) * (1 / 4)‖ < 1)
  refine ⟨andrews_partialTheta_transform (a := (1 / 2 : ℝ)) (b := 1 / 4) (A := 1 / 2)
    (B := 1 / 4) (q := 1 / 4) hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) haq hbq (mul_pow_ne_one_of_norm_lt_one hq
      (by norm_num : ‖-(1 / 4 : ℝ) / (1 / 2)‖ < 1)) (mul_pow_ne_one_of_norm_lt_one hq
      (by norm_num : ‖(1 / 2 : ℝ) * (1 / 4) * (1 / 4) / (1 / 2)‖ < 1)), ?_⟩
  have qp : ∀ a : ℝ, a < 1 → ∀ k, 0 < qPochhammer a (1 / 4) k :=
    fun a ha k ↦ TauCeti.qPochhammer_pos ha (by norm_num) (by norm_num) k
  have hge1 := ((summable_norm_two_qPochhammer_mul_pow (1 / 4 : ℝ)
    (-(1 / 2 : ℝ) * (1 / 4) * (1 / 4)) hq hq haq hbq).of_norm).le_tsum 0 fun k _ ↦ by
    have := qp _ (by norm_num : (1 / 4 : ℝ) < 1) k; have := qp _ (by norm_num : -(1 / 2 : ℝ) *
      (1 / 4) * (1 / 4) < 1) k; have := qp _ (by norm_num : -(1 / 2 : ℝ) * (1 / 4) < 1) k
    have := qp _ (by norm_num : -(1 / 4 : ℝ) * (1 / 4) < 1) k; positivity
  simp only [TauCeti.qPochhammer_zero, mul_one, div_one, pow_zero] at hge1; linarith

/-- Sharpness boundary divergence witness at $w = 1$. -/
theorem not_summable_rogersFine_at_one :
    ¬ Summable fun n : ℕ ↦ TauCeti.qPochhammer (0 : ℝ) (1 / 2) n /
      TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n * (1 : ℝ) ^ n := fun hs ↦ by
  have h1 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hs.tendsto_atTop_zero
    (Filter.Eventually.of_forall fun n ↦ by
      simp only [TauCeti.qPochhammer_zero_left, one_pow, mul_one]
      refine (one_le_div (TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := 1 / 2) (by norm_num)
        (by norm_num) (by norm_num) n)).mpr ?_; rw [TauCeti.qPochhammer_def]
      exact Finset.prod_le_one₀ (fun k _ ↦ sub_nonneg.mpr ((mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans (by norm_num)))
        (fun k _ ↦ sub_le_self _ (by positivity)))
  linarith

end Witnesses

end QCalculus
