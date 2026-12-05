module

public import PaperLib.Probability.Concentration.ChernoffKL
public import PaperLib.Probability.Concentration.HoeffdingConvex

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Complement
import TauCeti.Probability.Moments.Basic

/-!
# Bentkus Sharp Binomial Tail Bounds and Hoeffding–Bentkus Valid `p`-Values

This module proves Bentkus's sharp `e`-binomial upper- and lower-tail concentration inequalities
for finite sums of mutually independent `[0, 1]`-valued random variables and establishes exact
finite-sample super-uniformity of the Hoeffding–Bentkus lower-tail `p`-value under standard Lean
axioms.

## Main declarations

- `InformationTheory.convexOn_binaryKLDiv_left`, `InformationTheory.strictAntiOn_binaryKLDiv_left`,
  `InformationTheory.antitoneOn_binaryKLDiv_left`,
  `InformationTheory.continuousOn_binaryKLDiv_left`
- `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_one_mul_binomial_Ici`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_one_mul_binomial_Iic`
- `ProbabilityTheory.hoeffdingKLPValue`, `ProbabilityTheory.bentkusPValue`,
  `ProbabilityTheory.hoeffdingBentkusPValue`, and their `_def`, boundary, monotonicity, and
  measurability lemmas
- `ProbabilityTheory.iIndepFun.measureReal_hoeffdingKLPValue_le`,
  `ProbabilityTheory.iIndepFun.measureReal_bentkusPValue_le`,
  `ProbabilityTheory.iIndepFun.measureReal_hoeffdingBentkusPValue_le`,
  `ProbabilityTheory.exists_nontrivial_bentkus_pValue_witness`
-/

public section

open Filter MeasureTheory Real Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace InformationTheory

/-- **Left-argument convexity of `binaryKLDiv`** on `Set.Icc 0 1` for `p ∈ (0, 1)`. -/
theorem convexOn_binaryKLDiv_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ConvexOn ℝ (Set.Icc 0 1) (fun q ↦ binaryKLDiv q p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩; dsimp only
  rw [binaryKLDiv_eq_add_mul_klFun _ ⟨hp0, hp1⟩, binaryKLDiv_eq_add_mul_klFun x ⟨hp0, hp1⟩,
    binaryKLDiv_eq_add_mul_klFun y ⟨hp0, hp1⟩,
    show (a • x + b • y) / p = a • (x / p) + b • (y / p) by simp only [smul_eq_mul]; ring,
    show (1 - (a • x + b • y)) / (1 - p) = a • ((1 - x) / (1 - p)) + b • ((1 - y) / (1 - p)) by
      simp only [smul_eq_mul]
      rw [show 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) by linear_combination -hab,
        add_div, mul_div_assoc, mul_div_assoc]]
  have hk1 := convexOn_klFun.2 (div_nonneg hx.1 hp0.le) (div_nonneg hy.1 hp0.le) ha hb hab
  have hk2 := convexOn_klFun.2 (div_nonneg (sub_nonneg.mpr hx.2) h1p.le)
    (div_nonneg (sub_nonneg.mpr hy.2) h1p.le) ha hb hab
  simp only [smul_eq_mul] at hk1 hk2 ⊢
  linarith [mul_le_mul_of_nonneg_left hk1 hp0.le, mul_le_mul_of_nonneg_left hk2 h1p.le]

/-- **Strict decreasing property of `binaryKLDiv` on `[0, p]`** for `p ∈ (0, 1)`. -/
theorem strictAntiOn_binaryKLDiv_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAntiOn (fun q ↦ binaryKLDiv q p) (Set.Icc 0 p) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hden : 0 < p - q₁ := by linarith [hq₂.2]
  set t : ℝ := (q₂ - q₁) / (p - q₁)
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hlt) hden
  have ht_le1 : t ≤ 1 := (div_le_one hden).mpr (by linarith [hq₂.2])
  have hcomb : (1 - t) * q₁ + t * p = q₂ := by dsimp [t]; field_simp [hden.ne']; ring
  have hcvx := (convexOn_binaryKLDiv_left hp0 hp1).2 ⟨hq₁.1, hq₁.2.trans hp1.le⟩
    ⟨hp0.le, hp1.le⟩ (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
  simp only [smul_eq_mul, hcomb, binaryKLDiv_self, mul_zero, add_zero] at hcvx
  have hpos : 0 < binaryKLDiv q₁ p :=
    (binaryKLDiv_pos_iff ⟨hq₁.1, hq₁.2.trans hp1.le⟩ ⟨hp0, hp1⟩).mpr (by linarith [hq₂.2])
  exact hcvx.trans_lt (by nlinarith)

/-- **Antitonicity of `binaryKLDiv` on `[0, p]`** for `p ∈ (0, 1)`. -/
theorem antitoneOn_binaryKLDiv_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    AntitoneOn (fun q ↦ binaryKLDiv q p) (Set.Icc 0 p) :=
  (strictAntiOn_binaryKLDiv_left hp0 hp1).antitoneOn

/-- **Left-argument continuity of `binaryKLDiv` on `[0, p]`** for `p ∈ (0, 1)`. -/
theorem continuousOn_binaryKLDiv_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousOn (fun q ↦ binaryKLDiv q p) (Set.Icc 0 p) :=
  continuousOn_binaryKLDiv_prod.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ _ ↦ ⟨Set.mem_univ _, ⟨hp0, hp1⟩⟩

end InformationTheory

namespace ProbabilityTheory

private lemma measureReal_eq_zero_of_ae_not {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∉ s) : μ.real s = 0 := by
  have h0 : μ s = 0 := by simpa [ae_iff] using h
  simp [Measure.real, h0]

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    obtain ⟨hint, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha := hf a (Finset.mem_insert_self a t); simp_rw [Finset.sum_insert hat]
    exact ⟨ha.add hint, (integral_add ha hint).trans (by rw [heq])⟩

private def binomPmf (n : ℕ) (p : unitInterval) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j)

private lemma binomPmf_nonneg (n : ℕ) (p : unitInterval) (j : ℕ) : 0 ≤ binomPmf n p j :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 j))
    (pow_nonneg (sub_nonneg.mpr p.2.2) _)

private lemma binomPmf_pos {n : ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {j : ℕ} (hj : j ≤ n) : 0 < binomPmf n p j :=
  mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj)) (pow_pos hp0 j))
    (pow_pos (sub_pos.mpr hp1) _)

private lemma binomPmf_eq_zero_of_lt {n j : ℕ} (h : n < j) (p : unitInterval) :
    binomPmf n p j = 0 := by simp [binomPmf, Nat.choose_eq_zero_of_lt h]

private lemma binomial_real_Ici_eq_sum_Icc (n : ℕ) (p : unitInterval) (j : ℕ) :
    Bin(n, p).real (Set.Ici j) = ∑ r ∈ Finset.Icc j n, binomPmf n p r := by
  rw [show Bin(n, p).real (Set.Ici j) =
      ∫ x : ℕ, (Set.Ici j).indicator (fun _ ↦ (1 : ℝ)) x ∂Bin(n, p) by
        rw [integral_indicator MeasurableSet.of_discrete]; simp [Measure.real],
    integral_binomial, show Finset.Icc j n = (Finset.Iic n).filter (j ≤ ·) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Iic]; tauto,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ ↦ by
    by_cases hjr : j ≤ r <;> simp [binomPmf, Set.indicator, hjr, smul_eq_mul]

private lemma choose_log_concave {n j r : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r) (hr : r < n) :
    n.choose (j - 1) * n.choose (r + 1) ≤ n.choose j * n.choose r := by
  have h1 := Nat.choose_succ_right_eq n (j - 1); rw [Nat.sub_add_cancel hj] at h1
  have h2 := Nat.choose_succ_right_eq n r
  have hle : (n.choose (j - 1) * n.choose (r + 1)) * ((r + 1) * (n - (j - 1))) ≤
      (n.choose j * n.choose r) * ((r + 1) * (n - (j - 1))) :=
    calc (n.choose (j - 1) * n.choose (r + 1)) * ((r + 1) * (n - (j - 1)))
        = (n.choose (j - 1) * (n - (j - 1))) * (n.choose (r + 1) * (r + 1)) := by ring
      _ = (n.choose j * j) * (n.choose r * (n - r)) := by rw [← h1, h2]
      _ = (n.choose j * n.choose r) * (j * (n - r)) := by ring
      _ ≤ (n.choose j * n.choose r) * ((r + 1) * (n - (j - 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  exact Nat.le_of_mul_le_mul_right hle (Nat.mul_pos (Nat.succ_pos r) (by omega))

private lemma binomPmf_mul_ge (n : ℕ) (p : unitInterval) {j r : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r)
    (hr : r ≤ n) :
    binomPmf n p (j - 1) * binomPmf n p (r + 1) ≤ binomPmf n p j * binomPmf n p r := by
  rcases lt_or_eq_of_le hr with hr_lt | rfl
  · have hp_exp : (j - 1) + (r + 1) = j + r := by omega
    have hq_exp : (n - (j - 1)) + (n - (r + 1)) = (n - j) + (n - r) := by omega
    have h1 : binomPmf n p (j - 1) * binomPmf n p (r + 1) =
        ((n.choose (j - 1) * n.choose (r + 1) : ℕ) : ℝ) *
          ((p : ℝ) ^ (j + r) * (1 - (p : ℝ)) ^ ((n - j) + (n - r))) := by
      dsimp [binomPmf]; push_cast; rw [← hp_exp, ← hq_exp, pow_add, pow_add]; ring
    have h2 : binomPmf n p j * binomPmf n p r = ((n.choose j * n.choose r : ℕ) : ℝ) *
        ((p : ℝ) ^ (j + r) * (1 - (p : ℝ)) ^ ((n - j) + (n - r))) := by
      dsimp [binomPmf]; push_cast; rw [pow_add, pow_add]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast choose_log_concave hj hjr hr_lt)
      (mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _))
  · rw [binomPmf_eq_zero_of_lt (Nat.lt_succ_self r), mul_zero]
    exact mul_nonneg (binomPmf_nonneg r p j) (binomPmf_nonneg r p r)

private lemma binomial_tail_log_concave (n : ℕ) (p : unitInterval) {j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j ≤ n) :
    Bin(n, p).real (Set.Ici (j - 1)) * Bin(n, p).real (Set.Ici (j + 1)) ≤
      Bin(n, p).real (Set.Ici j) ^ 2 := by
  let T : ℕ → ℝ := fun m ↦ ∑ r ∈ Finset.Icc m n, binomPmf n p r
  simp_rw [binomial_real_Ici_eq_sum_Icc]; change T (j - 1) * T (j + 1) ≤ T j ^ 2
  have hrec1 : T (j - 1) = binomPmf n p (j - 1) + T j := by
    dsimp only [T]; rw [show Finset.Icc (j - 1) n = insert (j - 1) (Finset.Icc j n) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega)]
  have hrec2 : T j = binomPmf n p j + T (j + 1) := by
    dsimp only [T]; rw [show Finset.Icc j n = insert j (Finset.Icc (j + 1) n) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  have hshift : T (j + 1) = ∑ r ∈ Finset.Icc j n, binomPmf n p (r + 1) := by
    have hbij : ∑ s ∈ Finset.Icc (j + 1) (n + 1), binomPmf n p s =
        ∑ r ∈ Finset.Icc j n, binomPmf n p (r + 1) :=
      Finset.sum_bij (fun s _ ↦ s - 1)
        (fun s hs ↦ by simp only [Finset.mem_Icc] at hs ⊢; omega)
        (fun s₁ hs₁ s₂ hs₂ h ↦ by simp only [Finset.mem_Icc] at hs₁ hs₂; omega)
        (fun r hr ↦ ⟨r + 1, by simp only [Finset.mem_Icc] at hr ⊢; omega, by omega⟩)
        (fun s hs ↦ by simp only [Finset.mem_Icc] at hs; congr 1; omega)
    rwa [show Finset.Icc (j + 1) (n + 1) = insert (n + 1) (Finset.Icc (j + 1) n) by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp),
      binomPmf_eq_zero_of_lt (Nat.lt_succ_self n), zero_add] at hbij
  have halg : T j ^ 2 - T (j - 1) * T (j + 1) = ∑ r ∈ Finset.Icc j n,
      (binomPmf n p j * binomPmf n p r - binomPmf n p (j - 1) * binomPmf n p (r + 1)) := by
    have h1 : T j ^ 2 - T (j - 1) * T (j + 1) =
        binomPmf n p j * T j - binomPmf n p (j - 1) * T (j + 1) := by
      linear_combination T j * hrec2 - T (j + 1) * hrec1
    rw [h1, hshift]; dsimp only [T]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  linarith [Finset.sum_nonneg fun r hr ↦
    sub_nonneg.mpr (binomPmf_mul_ge n p hj1 (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2)]

private lemma exp_neg_one_lt_div_succ_pow {d : ℕ} (hd : 1 ≤ d) :
    Real.exp (-1) < ((d : ℝ) / ((d : ℝ) + 1)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlt1 : 1 + 1 / (d : ℝ) < Real.exp (1 / (d : ℝ)) := by
    linarith [Real.add_one_lt_exp (one_div_ne_zero hd_pos.ne')]
  have hpow : (1 + 1 / (d : ℝ)) ^ d < Real.exp 1 :=
    (pow_lt_pow_left₀ hlt1 (by positivity) (by omega)).trans_eq
      ((Real.exp_nat_mul _ d).symm.trans (by rw [mul_one_div_cancel hd_pos.ne']))
  have hbase_eq : (((d : ℝ) / ((d : ℝ) + 1)) ^ d)⁻¹ = (1 + 1 / (d : ℝ)) ^ d := by
    rw [← inv_pow, inv_div]; congr 1; field_simp [hd_pos.ne']
  have hratio_pos : 0 < ((d : ℝ) / ((d : ℝ) + 1)) ^ d := pow_pos (div_pos hd_pos (by linarith)) d
  have hmul := mul_lt_mul_of_pos_left (hbase_eq.trans_lt hpow) hratio_pos
  rw [mul_inv_cancel₀ hratio_pos.ne'] at hmul
  have hmul2 := mul_lt_mul_of_pos_right hmul (Real.exp_pos (-1))
  rwa [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul2

private lemma exists_mem_Icc_ratio_interval {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq0 : 0 ≤ q)
    (hqk : q ≤ (k : ℝ) / ((k : ℝ) + 1)) :
    ∃ d ∈ Finset.Icc 1 k, ((d : ℝ) - 1) / (d : ℝ) ≤ q ∧ q ≤ (d : ℝ) / ((d : ℝ) + 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · exact ⟨1, by simp, by norm_num; exact hq0, by simpa using hqk⟩
    · by_cases hqm : q ≤ (m : ℝ) / ((m : ℝ) + 1)
      · obtain ⟨d, hd, hdl, hdr⟩ := ih hm_pos hqm
        exact ⟨d, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1,
          (Finset.mem_Icc.mp hd).2.trans (Nat.le_succ m)⟩, hdl, hdr⟩
      · exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simp [le_of_not_ge hqm], hqk⟩

private lemma exp_neg_one_lt_mul_pow_mul_one_sub {d : ℕ} (hd : 1 ≤ d) {q : ℝ}
    (hq_lo : ((d : ℝ) - 1) / (d : ℝ) ≤ q) (hq_hi : q ≤ (d : ℝ) / ((d : ℝ) + 1)) :
    Real.exp (-1) < (d : ℝ) * q ^ (d - 1) * (1 - q) := by
  suffices hmono : ((d : ℝ) / ((d : ℝ) + 1)) ^ d ≤ (d : ℝ) * q ^ (d - 1) * (1 - q) from
    (exp_neg_one_lt_div_succ_pow hd).trans_le hmono
  rcases eq_or_lt_of_le hd with rfl | hd_gt1
  · simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul] at hq_hi ⊢
    norm_num at hq_hi ⊢; linarith
  · set m : ℕ := d - 1; have hm_pos : 1 ≤ m := by omega
    have hd_eq : d = m + 1 := by omega
    have hd_cast : (d : ℝ) = (m : ℝ) + 1 := by rw [hd_eq]; push_cast; ring
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    set r : ℝ := (d : ℝ) / ((d : ℝ) + 1); have hr_pos : 0 < r := div_pos (by positivity) hd1_pos
    have hq_lo' : (m : ℝ) / ((m : ℝ) + 1) ≤ q :=
      (show ((d : ℝ) - 1) / (d : ℝ) = (m : ℝ) / ((m : ℝ) + 1) by rw [hd_cast]; ring) ▸ hq_lo
    have h1q_pos : 0 < 1 - q :=
      sub_pos.mpr (hq_hi.trans_lt ((div_lt_one hd1_pos).mpr (by linarith)))
    have hbern : 1 + (m : ℝ) * (-((r - q) / r)) ≤ (q / r) ^ m := by
      have hq_pos : 0 < q := (div_pos (Nat.cast_pos.mpr hm_pos) hm1_pos).trans_le hq_lo'
      have hge : (-2 : ℝ) ≤ -((r - q) / r) := by
        linarith [(div_lt_one hr_pos).mpr (by linarith : r - q < r)]
      simpa [nsmul_eq_mul, show 1 + (-((r - q) / r)) = q / r by field_simp [hr_pos.ne']; ring]
        using one_add_mul_le_pow hge m
    have hmq : (m : ℝ) ≤ q * ((m : ℝ) + 1) := by
      simpa [div_mul_cancel₀ _ hm1_pos.ne'] using mul_le_mul_of_nonneg_right hq_lo' hm1_pos.le
    have hm_1q : (m : ℝ) * (1 - q) ≤ r := by
      linarith [show (m : ℝ) * (1 - q) = (m : ℝ) - q * ((m : ℝ) + 1) + q by ring,
        show q ≤ r from hq_hi]
    have hlin_le : (1 - r) / (1 - q) ≤ 1 + (m : ℝ) * (-((r - q) / r)) := by
      have hdiv : (m : ℝ) * (r - q) / r ≤ (r - q) / (1 - q) := by
        rw [div_le_div_iff₀ hr_pos h1q_pos]; nlinarith [sub_nonneg.mpr hq_hi]
      rw [show (1 - r) / (1 - q) = 1 - (r - q) / (1 - q) by field_simp [h1q_pos.ne']; ring,
        show 1 + (m : ℝ) * (-((r - q) / r)) = 1 - (m : ℝ) * (r - q) / r by ring]; linarith
    have hprod_le : r ^ m * (1 - r) ≤ q ^ m * (1 - q) := by
      linarith [(div_le_div_iff₀ h1q_pos (pow_pos hr_pos m)).mp
        (hlin_le.trans (div_pow q r m ▸ hbern))]
    have hdr : (d : ℝ) * (1 - r) = r := by dsimp [r]; field_simp [hd1_pos.ne']; ring
    rw [show ((d : ℝ) / ((d : ℝ) + 1)) ^ d = r ^ (m + 1) by rw [← hd_eq], pow_succ,
      show r ^ m * r = (d : ℝ) * (r ^ m * (1 - r)) by linear_combination -r ^ m * hdr]
    exact (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg d)).trans_eq (by ring)

private lemma binomial_hinge_integral_eq_sum_Ici (n m : ℕ) (p : unitInterval) :
    ∫ x : ℝ, max 0 (x - (m : ℝ)) ∂Bin(ℝ, n, p) =
      ∑ j ∈ Finset.Icc (m + 1) n, Bin(n, p).real (Set.Ici j) := by
  rw [integral_map_cast_binomial]
  have hterm : ∀ r ∈ Finset.Iic n,
      max 0 ((r : ℝ) - (m : ℝ)) = ∑ j ∈ Finset.Icc (m + 1) n, (if j ≤ r then (1 : ℝ) else 0) := by
    intro r hr; have hrn : r ≤ n := Finset.mem_Iic.mp hr
    rw [← Finset.sum_filter, show (Finset.Icc (m + 1) n).filter (· ≤ r) = Finset.Icc (m + 1) r by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
      Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    by_cases hmr : m ≤ r
    · rw [show r + 1 - (m + 1) = r - m by omega, Nat.cast_sub hmr]
      exact max_eq_right (sub_nonneg.mpr (by exact_mod_cast hmr))
    · rw [show r + 1 - (m + 1) = 0 by omega, Nat.cast_zero]
      exact max_eq_left (by
        linarith [show (r : ℝ) ≤ (m : ℝ) by exact_mod_cast (by omega : r ≤ m)])
  have h1 : ∑ r ∈ Finset.Iic n,
      ((n.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (n - r)) • max 0 ((r : ℝ) - (m : ℝ)) =
      ∑ r ∈ Finset.Iic n, ∑ j ∈ Finset.Icc (m + 1) n, (if j ≤ r then binomPmf n p r else 0) :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [smul_eq_mul, hterm r hr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hjr : j ≤ r <;> simp [binomPmf, hjr]
  rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [binomial_real_Ici_eq_sum_Icc, ← Finset.sum_filter]
  congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]; tauto

private lemma exists_hinge_witness_of_tail_lt_exp_neg_one {n k : ℕ} {p : unitInterval}
    (hk_pos : 1 ≤ k) (hkn : k ≤ n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hTk_lt : Bin(n, p).real (Set.Ici k) < Real.exp (-1)) :
    ∃ d ∈ Finset.Icc 1 k, ∫ x : ℝ, max 0 (x - ((k - d : ℕ) : ℝ)) ∂Bin(ℝ, n, p) ≤
      (d : ℝ) * Real.exp 1 * Bin(n, p).real (Set.Ici k) := by
  let T : ℕ → ℝ := fun j ↦ Bin(n, p).real (Set.Ici j)
  have hT_pos : ∀ j ≤ n, 0 < T j := fun j hj ↦ by
    dsimp only [T]; rw [binomial_real_Ici_eq_sum_Icc]
    exact lt_of_lt_of_le (binomPmf_pos hp0 hp1 le_rfl)
      (Finset.single_le_sum (fun r _ ↦ binomPmf_nonneg n p r) (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩))
  have hT_zero : ∀ j, n < j → T j = 0 := fun j hj ↦ by
    dsimp only [T]; rw [binomial_real_Ici_eq_sum_Icc, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
  have hT0 : T 0 = 1 := by
    dsimp only [T]; rw [show (Set.Ici 0 : Set ℕ) = Set.univ from Set.ext fun _ ↦ by simp,
      probReal_univ]
  set q : ℝ := T k / T (k - 1)
  have hq_pos : 0 < q := div_pos (hT_pos k hkn) (hT_pos (k - 1) (by omega))
  have hq_lt1 : q < 1 := by
    refine (div_lt_one (hT_pos (k - 1) (by omega))).mpr ?_; dsimp only [T]
    rw [binomial_real_Ici_eq_sum_Icc n p (k - 1), binomial_real_Ici_eq_sum_Icc n p k,
      show Finset.Icc (k - 1) n = insert (k - 1) (Finset.Icc k n) by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega)]
    linarith [binomPmf_pos hp0 hp1 (by omega : k - 1 ≤ n)]
  have hratio_anti : ∀ j, 1 ≤ j → j ≤ n → T (j + 1) / T j ≤ T j / T (j - 1) := fun j hj1 hjn ↦ by
    rw [div_le_div_iff₀ (hT_pos j hjn) (hT_pos (j - 1) (by omega))]
    linarith [binomial_tail_log_concave n p hj1 hjn]
  have hstep_up : ∀ j, k - 1 ≤ j → T (j + 1) ≤ q * T j := fun j hj ↦ by
    by_cases hjn : j ≤ n
    · refine (div_le_iff₀ (hT_pos j hjn)).mp ?_
      obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hj
      induction s' with
      | zero => simp [q, show k - 1 + 0 + 1 = k by omega]
      | succ s' ih =>
        exact (hratio_anti (k - 1 + s' + 1) (by omega) (by omega)).trans
          (ih (by omega) (by omega))
    · rw [hT_zero (j + 1) (by omega), hT_zero j (by omega), mul_zero]
  have hstep_down : ∀ j, 1 ≤ j → j ≤ k → q * T (j - 1) ≤ T j := fun j hj1 hjk ↦ by
    refine (le_div_iff₀ (hT_pos (j - 1) (by omega))).mp ?_
    obtain ⟨s', hs'⟩ := Nat.exists_eq_add_of_le hjk
    induction s' generalizing j with
    | zero => simp [q, hs']
    | succ s' ih =>
      exact (ih (j + 1) (by omega) (by omega) (by omega)).trans (hratio_anti j hj1 (by omega))
  have hdown_pow : ∀ r ≤ k, q ^ r * T (k - r) ≤ T k := fun r hr ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      have h1 := hstep_down (k - r) (by omega) (by omega)
      rw [show k - r - 1 = k - (r + 1) by omega] at h1
      exact (show q ^ (r + 1) * T (k - (r + 1)) = q ^ r * (q * T (k - (r + 1))) by
        rw [pow_succ]; ring) ▸ (mul_le_mul_of_nonneg_left h1 (pow_nonneg hq_pos.le r)).trans
          (ih (Nat.lt_of_succ_le hr).le)
  have hup_pow : ∀ r : ℕ, T (k + r) ≤ T k * q ^ r := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show k + (r + 1) = (k + r) + 1 by omega]
      exact (hstep_up (k + r) (by omega)).trans
        ((mul_le_mul_of_nonneg_left ih hq_pos.le).trans_eq (by rw [pow_succ]; ring))
  have hq_upper : q ≤ (k : ℝ) / ((k : ℝ) + 1) := by
    by_contra hgt; push Not at hgt
    have h0 := hdown_pow k le_rfl; rw [Nat.sub_self, hT0, mul_one] at h0
    have hpow_le : ((k : ℝ) / ((k : ℝ) + 1)) ^ k ≤ q ^ k :=
      pow_le_pow_left₀ (by positivity) hgt.le k
    linarith [exp_neg_one_lt_div_succ_pow hk_pos, show T k < Real.exp (-1) from hTk_lt]
  obtain ⟨d, hd_mem, hqd_lo, hqd_hi⟩ := exists_mem_Icc_ratio_interval hk_pos hq_pos.le hq_upper
  obtain ⟨hd_pos, _⟩ := Finset.mem_Icc.mp hd_mem
  refine ⟨d, hd_mem, ?_⟩; set m : ℕ := k - d; rw [binomial_hinge_integral_eq_sum_Ici]
  have hT_geom : ∀ i : ℕ, T (m + 1 + i) ≤ (T k / q ^ (d - 1)) * q ^ i := fun i ↦ by
    have hqd_pos : 0 < q ^ (d - 1) := pow_pos hq_pos (d - 1)
    by_cases hi : i ≤ d - 1
    · rw [show m + 1 + i = k - (d - 1 - i) by omega, div_mul_eq_mul_div, le_div_iff₀' hqd_pos,
        show q ^ (d - 1) = q ^ (d - 1 - i) * q ^ i by rw [← pow_add]; congr 1; omega]
      have hle := mul_le_mul_of_nonneg_left (hdown_pow (d - 1 - i) (by omega))
        (pow_nonneg hq_pos.le i)
      linarith [show q ^ (d - 1 - i) * q ^ i * T (k - (d - 1 - i)) =
        q ^ i * (q ^ (d - 1 - i) * T (k - (d - 1 - i))) by ring]
    · rw [show m + 1 + i = k + (i - (d - 1)) by omega]
      refine (hup_pow (i - (d - 1))).trans_eq ?_
      rw [show q ^ i = q ^ (d - 1) * q ^ (i - (d - 1)) by rw [← pow_add]; congr 1; omega]
      field_simp [hqd_pos.ne']
  have hreindex : ∑ j ∈ Finset.Icc (m + 1) n, T j = ∑ i ∈ Finset.range (n - m), T (m + 1 + i) :=
    Finset.sum_bij (fun j _ ↦ j - (m + 1))
      (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun i hi ↦ ⟨m + 1 + i, by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega,
        by omega⟩)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; congr 1; omega)
  have hgeom_le : ∑ i ∈ Finset.range (n - m), q ^ i ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ (sub_pos.mpr hq_lt1)]
    linarith [geom_sum_mul_neg q (n - m), pow_nonneg hq_pos.le (n - m)]
  have hTk_nn : 0 ≤ T k / q ^ (d - 1) := div_nonneg (hT_pos k hkn).le (pow_nonneg hq_pos.le _)
  have hdenom_gt := exp_neg_one_lt_mul_pow_mul_one_sub hd_pos hqd_lo hqd_hi
  have hd_cast_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  calc ∑ j ∈ Finset.Icc (m + 1) n, T j
      = ∑ i ∈ Finset.range (n - m), T (m + 1 + i) := hreindex
    _ ≤ ∑ i ∈ Finset.range (n - m), (T k / q ^ (d - 1)) * q ^ i :=
        Finset.sum_le_sum fun i _ ↦ hT_geom i
    _ = (T k / q ^ (d - 1)) * ∑ i ∈ Finset.range (n - m), q ^ i := (Finset.mul_sum ..).symm
    _ ≤ (T k / q ^ (d - 1)) * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom_le hTk_nn
    _ = (d : ℝ) * (T k / ((d : ℝ) * q ^ (d - 1) * (1 - q))) := by field_simp [hd_cast_pos.ne']
    _ ≤ (d : ℝ) * (T k / Real.exp (-1)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (hT_pos k hkn).le (Real.exp_pos (-1)) hdenom_gt.le)
        hd_cast_pos.le
    _ = (d : ℝ) * Real.exp 1 * T k := by rw [Real.exp_neg, div_inv_eq_mul]; ring

namespace iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

/-- **Bentkus's sharp `e`-binomial upper-tail inequality** under `∑ i ∈ s, ∫ X i ≤ s.card * p`. -/
theorem measureReal_sum_ge_le_exp_one_mul_binomial_Ici (hIndep : iIndepFun X μ)
    {s : Finset ι} {p : unitInterval} (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ (s.card : ℝ) * (p : ℝ)) (k : ℕ) :
    μ.real {ω | (k : ℝ) ≤ ∑ i ∈ s, X i ω} ≤ Real.exp 1 * Bin(s.card, p).real (Set.Ici k) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  set n : ℕ := s.card; have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  rcases k.eq_zero_or_pos with rfl | hk_pos
  · rw [show (Set.Ici 0 : Set ℕ) = Set.univ from Set.ext fun _ ↦ by simp, probReal_univ, mul_one]
    exact measureReal_le_one.trans he1
  · rcases lt_or_ge n k with hnk | hkn
    · rw [measureReal_eq_zero_of_ae_not (by
        filter_upwards [(eventually_all_finset s).mpr hBdd] with ω hω hge
        have hle : ∑ i ∈ s, X i ω ≤ (n : ℝ) :=
          (Finset.sum_le_sum fun i hi ↦ (hω i hi).2).trans_eq (by simp [n])
        linarith [show (n : ℝ) < (k : ℝ) by exact_mod_cast hnk, Set.mem_ofPred_eq.mp hge])]
      positivity
    · rcases p.2.1.eq_or_lt with hp0_eq | hp0
      · let S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, X i ω
        have hS_nn : 0 ≤ᵐ[μ] S := ((eventually_all_finset s).mpr hBdd).mono fun _ hω ↦
          Finset.sum_nonneg fun i hi ↦ (hω i hi).1
        obtain ⟨hS_int, hS_eq⟩ := integrable_and_integral_finset_sum s
          fun i hi ↦ Integrable.of_mem_Icc 0 1 (hMeas i hi) (hBdd i hi)
        have hS_zero_ae : S =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hS_nn hS_int).mp
          (le_antisymm (hS_eq.trans_le (by simpa [← hp0_eq] using hmean))
            (integral_nonneg_of_ae hS_nn))
        rw [measureReal_eq_zero_of_ae_not (hS_zero_ae.mono fun ω hω hge ↦ by
          change S ω = 0 at hω
          linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk_pos, Set.mem_ofPred_eq.mp hge])]
        positivity
      · rcases p.2.2.eq_or_lt with hp1_eq | hp1
        · have hbin1 : (1 : ℝ) ≤ Bin(n, p).real (Set.Ici k) :=
            (by rw [binomial_real_self, hp1_eq, one_pow] : (1 : ℝ) = Bin(n, p).real {n}).trans_le
              (measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr hkn)))
          exact measureReal_le_one.trans
            (he1.trans (le_mul_of_one_le_right (Real.exp_pos 1).le hbin1))
        · by_cases hTk_ge : Real.exp (-1) ≤ Bin(n, p).real (Set.Ici k)
          · exact measureReal_le_one.trans
              ((by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] :
                (1 : ℝ) = Real.exp 1 * Real.exp (-1)).trans_le
                (mul_le_mul_of_nonneg_left hTk_ge (Real.exp_pos 1).le))
          · obtain ⟨d, hd_mem, hhinge⟩ := exists_hinge_witness_of_tail_lt_exp_neg_one
              hk_pos hkn hp0 hp1 (lt_of_not_ge hTk_ge)
            obtain ⟨hd_pos, hd_le_k⟩ := Finset.mem_Icc.mp hd_mem
            set m : ℕ := k - d; have hkm : m + d = k := Nat.sub_add_cancel hd_le_k
            let g : ℝ → ℝ := fun x ↦ max 0 (x - (m : ℝ))
            have hg_conv : ConvexOn ℝ Set.univ g :=
              (convexOn_const 0 convex_univ).sup ⟨convex_univ, fun _ _ _ _ _ _ _ _ hab ↦ by
                simp only [smul_eq_mul]; linear_combination (m : ℝ) * hab⟩
            have hg_mono : Monotone g := fun _ _ hab ↦ max_le_max le_rfl (sub_le_sub_right hab _)
            have hhoeff :=
              hIndep.integral_sum_le_integral_binomial_of_convex hMeas hBdd hmean hg_conv hg_mono
            let S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, X i ω
            have hS_meas : AEMeasurable S μ := Finset.aemeasurable_fun_sum s hMeas
            let S' : Ω → ℝ := hS_meas.mk S; have hS_ae : S =ᵐ[μ] S' := hS_meas.ae_eq_mk
            have hmarkov : (d : ℝ) * μ.real {ω | (k : ℝ) ≤ S ω} ≤ ∫ ω, g (S ω) ∂μ := by
              have hev : ({ω | (k : ℝ) ≤ S ω} : Set Ω) =ᵐ[μ] {ω | (k : ℝ) ≤ S' ω} :=
                hS_ae.mono fun _ hω ↦ by simp [hω]
              rw [measureReal_congr hev]
              have hmeas_ev : MeasurableSet {ω | (k : ℝ) ≤ S' ω} :=
                measurableSet_Ici.preimage hS_meas.measurable_mk
              have hcont : Continuous g :=
                continuous_const.max (continuous_id.sub continuous_const)
              have hgS_int : Integrable (fun ω ↦ g (S ω)) μ := by
                refine Integrable.of_bound
                  (hcont.measurable.comp_aemeasurable hS_meas).aestronglyMeasurable (n : ℝ) ?_
                filter_upwards [(eventually_all_finset s).mpr hBdd] with ω hω
                have hle : S ω ≤ (n : ℝ) :=
                  (Finset.sum_le_sum fun i hi ↦ (hω i hi).2).trans_eq (by simp [n])
                rw [Real.norm_of_nonneg (le_max_left 0 _)]
                exact max_le (Nat.cast_nonneg n) (by linarith [Nat.cast_nonneg (α := ℝ) m])
              have hpt : ∀ ω, {ω | (k : ℝ) ≤ S' ω}.indicator (fun _ ↦ (d : ℝ)) ω ≤ g (S' ω) :=
                fun ω ↦ by
                  by_cases hω : ω ∈ {ω | (k : ℝ) ≤ S' ω}
                  · rw [Set.indicator_of_mem hω]
                    exact le_max_of_le_right (by
                      linarith [show (k : ℝ) = (m : ℝ) + (d : ℝ) by exact_mod_cast hkm.symm,
                        Set.mem_ofPred_eq.mp hω])
                  · rw [Set.indicator_of_notMem hω]; exact le_max_left 0 _
              rw [show (d : ℝ) * μ.real {ω | (k : ℝ) ≤ S' ω} =
                  ∫ ω, {ω | (k : ℝ) ≤ S' ω}.indicator (fun _ ↦ (d : ℝ)) ω ∂μ by
                    rw [integral_indicator hmeas_ev]; simp [Measure.real, mul_comm],
                integral_congr_ae (hS_ae.mono fun _ hω ↦ congrArg g hω)]
              exact integral_mono ((integrable_const (d : ℝ)).indicator hmeas_ev)
                (hgS_int.congr (hS_ae.mono fun _ hω ↦ congrArg g hω)) hpt
            exact le_of_mul_le_mul_left
              ((hmarkov.trans (hhoeff.trans hhinge)).trans_eq (mul_assoc _ _ _))
              (Nat.cast_pos.mpr hd_pos)

/-- **Bentkus's sharp `e`-binomial lower-tail inequality** under `s.card * p ≤ ∑ i ∈ s, ∫ X i`. -/
theorem measureReal_sum_le_le_exp_one_mul_binomial_Iic (hIndep : iIndepFun X μ)
    {s : Finset ι} {p : unitInterval} (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : (s.card : ℝ) * (p : ℝ) ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ) (k : ℕ) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (k : ℝ)} ≤ Real.exp 1 * Bin(s.card, p).real (Set.Iic k) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  rcases lt_or_ge s.card k with hlt | hle
  · have hcongr : (Set.Iic k : Set ℕ) =ᵐ[Bin(s.card, p)] Set.univ :=
      (ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(s.card, p)))).mono
        fun m hm ↦ ⟨fun _ ↦ Set.mem_univ m, fun _ ↦ (id hm).trans hlt.le⟩
    rw [measureReal_congr hcongr, probReal_univ, mul_one]
    exact measureReal_le_one.trans (Real.one_le_exp zero_le_one)
  · let Y : ι → Ω → ℝ := fun i ω ↦ 1 - X i ω
    have hY_indep : iIndepFun Y μ :=
      hIndep.comp (fun _ x ↦ 1 - x) (fun _ ↦ measurable_const.sub measurable_id)
    have hY_meas : ∀ i ∈ s, AEMeasurable (Y i) μ := fun i hi ↦ aemeasurable_const.sub (hMeas i hi)
    have hY_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
      (hBdd i hi).mono fun _ hω ↦ ⟨sub_nonneg.mpr hω.2, sub_le_self 1 hω.1⟩
    have hY_mean : ∑ i ∈ s, ∫ ω, Y i ω ∂μ ≤ (s.card : ℝ) * (unitInterval.symm p : ℝ) := by
      have hterm : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 1 - ∫ ω, X i ω ∂μ := fun i hi ↦ by
        have hXi := Integrable.of_mem_Icc 0 1 (hMeas i hi) (hBdd i hi)
        rw [integral_sub (integrable_const 1) hXi]; simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, unitInterval.coe_symm_eq]; linarith
    have hset : {ω | ∑ i ∈ s, X i ω ≤ (k : ℝ)} =
        {ω | ((s.card - k : ℕ) : ℝ) ≤ ∑ i ∈ s, Y i ω} := by
      ext ω; simp only [Y, Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one, Nat.cast_sub hle]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have htail_eq : Bin(s.card, unitInterval.symm p).real (Set.Ici (s.card - k)) =
        Bin(s.card, p).real (Set.Iic k) := by
      rw [← TauCeti.Probability.map_sub_binomial s.card p,
        map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
      refine measureReal_congr ((ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(s.card, p)))).mono
        fun m hm ↦ ?_)
      dsimp only [id_eq] at hm
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; omega
    rw [hset, ← htail_eq]
    exact hY_indep.measureReal_sum_ge_le_exp_one_mul_binomial_Ici hY_meas hY_bdd hY_mean
      (s.card - k)

end iIndepFun

/-- **Chernoff–Hoeffding binary-KL lower-tail `p`-value**. -/
noncomputable def hoeffdingKLPValue (rHat α : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv (min rHat α) α)

/-- Defining formula for `hoeffdingKLPValue`. -/
theorem hoeffdingKLPValue_def (rHat α : ℝ) (n : ℕ) : hoeffdingKLPValue rHat α n =
    Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv (min rHat α) α) := by rfl

/-- **Bentkus `e`-binomial lower-tail `p`-value**. -/
noncomputable def bentkusPValue (rHat : ℝ) (α : unitInterval) (n : ℕ) : ℝ :=
  Real.exp 1 * Bin(n, α).real (Set.Iic ⌈(n : ℝ) * rHat⌉₊)

/-- Defining formula for `bentkusPValue`. -/
theorem bentkusPValue_def (rHat : ℝ) (α : unitInterval) (n : ℕ) :
    bentkusPValue rHat α n = Real.exp 1 * Bin(n, α).real (Set.Iic ⌈(n : ℝ) * rHat⌉₊) := by rfl

/-- **Combined Hoeffding–Bentkus lower-tail `p`-value**. -/
noncomputable def hoeffdingBentkusPValue (rHat : ℝ) (α : unitInterval) (n : ℕ) : ℝ :=
  min (hoeffdingKLPValue rHat (α : ℝ) n) (bentkusPValue rHat α n)

/-- Defining formula for `hoeffdingBentkusPValue`. -/
theorem hoeffdingBentkusPValue_def (rHat : ℝ) (α : unitInterval) (n : ℕ) :
    hoeffdingBentkusPValue rHat α n =
      min (hoeffdingKLPValue rHat (α : ℝ) n) (bentkusPValue rHat α n) := by rfl

/-- At `n = 0`, `hoeffdingKLPValue rHat α 0 = 1`. -/
@[simp, grind =]
theorem hoeffdingKLPValue_zero_nat (rHat α : ℝ) : hoeffdingKLPValue rHat α 0 = 1 := by
  simp [hoeffdingKLPValue_def]

/-- Strict positivity of `hoeffdingKLPValue`. -/
theorem hoeffdingKLPValue_pos (rHat α : ℝ) (n : ℕ) : 0 < hoeffdingKLPValue rHat α n := by
  rw [hoeffdingKLPValue_def]; exact Real.exp_pos _

/-- Nonnegativity of `hoeffdingKLPValue`. -/
theorem hoeffdingKLPValue_nonneg (rHat α : ℝ) (n : ℕ) : 0 ≤ hoeffdingKLPValue rHat α n :=
  (hoeffdingKLPValue_pos rHat α n).le

/-- Nonnegativity of `bentkusPValue`. -/
theorem bentkusPValue_nonneg (rHat : ℝ) (α : unitInterval) (n : ℕ) :
    0 ≤ bentkusPValue rHat α n := by
  rw [bentkusPValue_def]; exact mul_nonneg (Real.exp_pos 1).le measureReal_nonneg

/-- Nonnegativity of `hoeffdingBentkusPValue`. -/
theorem hoeffdingBentkusPValue_nonneg (rHat : ℝ) (α : unitInterval) (n : ℕ) :
    0 ≤ hoeffdingBentkusPValue rHat α n :=
  le_min (hoeffdingKLPValue_nonneg rHat (α : ℝ) n) (bentkusPValue_nonneg rHat α n)

/-- Above the target threshold (`α ≤ rHat`), `hoeffdingKLPValue rHat α n = 1`. -/
theorem hoeffdingKLPValue_of_le {rHat α : ℝ} (h : α ≤ rHat) (n : ℕ) :
    hoeffdingKLPValue rHat α n = 1 := by
  rw [hoeffdingKLPValue_def, min_eq_right h, InformationTheory.binaryKLDiv_self, mul_zero,
    Real.exp_zero]

/-- **Exact evaluation at empirical risk `0`**: `hoeffdingBentkusPValue 0 α n = (1 - α) ^ n`. -/
@[simp, grind =]
theorem hoeffdingBentkusPValue_zero_left (α : unitInterval) (n : ℕ) :
    hoeffdingBentkusPValue 0 α n = (1 - (α : ℝ)) ^ n := by
  rw [hoeffdingBentkusPValue_def, show bentkusPValue 0 α n = Real.exp 1 * (1 - (α : ℝ)) ^ n by
    rw [bentkusPValue_def, mul_zero, Nat.ceil_zero,
      show (Set.Iic 0 : Set ℕ) = {0} from Set.ext fun _ ↦ by simp, binomial_real_zero]]
  rcases n.eq_zero_or_pos with rfl | hn_pos
  · rw [hoeffdingKLPValue_zero_nat, pow_zero, mul_one]
    exact min_eq_left (Real.one_le_exp zero_le_one)
  · rcases α.2.2.eq_or_lt with hα1 | hα_lt1
    · rw [hα1, sub_self, zero_pow hn_pos.ne', mul_zero]
      exact min_eq_right (hoeffdingKLPValue_nonneg 0 1 n)
    · rw [show hoeffdingKLPValue 0 (α : ℝ) n = (1 - (α : ℝ)) ^ n by
        rw [hoeffdingKLPValue_def, min_eq_left α.2.1, InformationTheory.binaryKLDiv_zero_left]
        conv_rhs => rw [← Real.exp_log (sub_pos.mpr hα_lt1), ← Real.exp_nat_mul]
        congr 1; ring]
      exact min_eq_left (le_mul_of_one_le_left (pow_nonneg (sub_nonneg.mpr α.2.2) n)
        (Real.one_le_exp zero_le_one))

/-- **Monotonicity of `hoeffdingKLPValue` on `[0, ∞)`** for `α ∈ [0, 1)`. -/
theorem monotoneOn_hoeffdingKLPValue {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (n : ℕ) :
    MonotoneOn (fun r ↦ hoeffdingKLPValue r α n) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr; dsimp only
  rcases hα0.eq_or_lt with rfl | hα_pos
  · simp [hoeffdingKLPValue_def, min_eq_right (Set.mem_Ici.mp hr₁),
      min_eq_right (Set.mem_Ici.mp hr₂)]
  · rw [hoeffdingKLPValue_def, hoeffdingKLPValue_def]; refine Real.exp_le_exp.mpr ?_
    nlinarith [InformationTheory.antitoneOn_binaryKLDiv_left hα_pos hα1
      ⟨le_min hr₁ hα0, min_le_right _ _⟩ ⟨le_min hr₂ hα0, min_le_right _ _⟩
      (min_le_min_right α hr), Nat.cast_nonneg (α := ℝ) n]

/-- **Global monotonicity of `bentkusPValue` on `ℝ`**. -/
theorem monotone_bentkusPValue (α : unitInterval) (n : ℕ) :
    Monotone (fun r ↦ bentkusPValue r α n) := by
  intro r₁ r₂ hr; dsimp only; rw [bentkusPValue_def, bentkusPValue_def]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.Iic_subset_Iic.mpr
    (Nat.ceil_mono (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n))))) (Real.exp_pos 1).le

/-- **Monotonicity of `hoeffdingBentkusPValue` on `[0, ∞)`** for `(α : ℝ) < 1`. -/
theorem monotoneOn_hoeffdingBentkusPValue {α : unitInterval} (hα1 : (α : ℝ) < 1) (n : ℕ) :
    MonotoneOn (fun r ↦ hoeffdingBentkusPValue r α n) (Set.Ici 0) :=
  fun _ hr₁ _ hr₂ hr ↦ min_le_min (monotoneOn_hoeffdingKLPValue α.2.1 hα1 n hr₁ hr₂ hr)
    (monotone_bentkusPValue α n hr)

/-- **Borel measurability of `hoeffdingKLPValue`**. -/
theorem measurable_hoeffdingKLPValue (α : ℝ) (n : ℕ) :
    Measurable (fun r ↦ hoeffdingKLPValue r α n) := by
  simp only [hoeffdingKLPValue_def, InformationTheory.binaryKLDiv_def]
  have hm_min : Measurable (fun r : ℝ ↦ min r α) := measurable_id.min measurable_const
  have hm_1min : Measurable (fun r : ℝ ↦ 1 - min r α) := measurable_const.sub hm_min
  exact Real.measurable_exp.comp (measurable_const.mul
    ((hm_min.mul (Real.measurable_log.comp (hm_min.div measurable_const))).add
      (hm_1min.mul (Real.measurable_log.comp (hm_1min.div measurable_const)))))

/-- **Borel measurability of `bentkusPValue`**. -/
theorem measurable_bentkusPValue (α : unitInterval) (n : ℕ) :
    Measurable (fun r ↦ bentkusPValue r α n) := (monotone_bentkusPValue α n).measurable

/-- **Borel measurability of `hoeffdingBentkusPValue`**. -/
theorem measurable_hoeffdingBentkusPValue (α : unitInterval) (n : ℕ) :
    Measurable (fun r ↦ hoeffdingBentkusPValue r α n) :=
  (measurable_hoeffdingKLPValue (α : ℝ) n).min (measurable_bentkusPValue α n)

private lemma sublevel_min_eq_or {S : Set ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MonotoneOn f₁ S) (hf₂ : MonotoneOn f₂ S) (u : ℝ) :
    ({r ∈ S | min (f₁ r) (f₂ r) ≤ u} = {r ∈ S | f₁ r ≤ u}) ∨
      ({r ∈ S | min (f₁ r) (f₂ r) ≤ u} = {r ∈ S | f₂ r ≤ u}) := by
  by_cases hex : ∃ x ∈ S, f₁ x ≤ u ∧ u < f₂ x
  · obtain ⟨x, hxS, hx1, hx2⟩ := hex; left; ext r; simp only [Set.mem_ofPred_eq, min_le_iff]
    refine ⟨fun ⟨hrS, hr⟩ ↦ ⟨hrS, ?_⟩, fun ⟨hrS, hr⟩ ↦ ⟨hrS, Or.inl hr⟩⟩
    exact hr.elim id fun hr2 ↦
      (hf₁ hrS hxS (lt_of_not_ge fun hge ↦ by linarith [hf₂ hxS hrS hge]).le).trans hx1
  · push Not at hex; right; ext r; simp only [Set.mem_ofPred_eq, min_le_iff]
    exact ⟨fun ⟨hrS, hr⟩ ↦ ⟨hrS, hr.elim (hex r hrS) id⟩, fun ⟨hrS, hr⟩ ↦ ⟨hrS, Or.inr hr⟩⟩

namespace iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

private lemma ae_empMean_eq_one_of_sum_integral_ge_card [IsProbabilityMeasure μ] {s : Finset ι}
    (hs : s.Nonempty) (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : (s.card : ℝ) ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ) :
    ∀ᵐ ω ∂μ, (∑ i ∈ s, X i ω) / (s.card : ℝ) = 1 := by
  let D : Ω → ℝ := fun ω ↦ (s.card : ℝ) - ∑ i ∈ s, X i ω
  have hD_nn : 0 ≤ᵐ[μ] D := ((eventually_all_finset s).mpr hBdd).mono fun ω hω ↦ by
    have hle : ∑ i ∈ s, X i ω ≤ (s.card : ℝ) :=
      (Finset.sum_le_sum fun i hi ↦ (hω i hi).2).trans_eq (by simp)
    dsimp [D]; linarith
  obtain ⟨hS_int, hS_eq⟩ := integrable_and_integral_finset_sum s
    fun i hi ↦ Integrable.of_mem_Icc 0 1 (hMeas i hi) (hBdd i hi)
  have hD_zero : D =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hD_nn ((integrable_const _).sub hS_int)).mp
      (le_antisymm (by
        rw [integral_sub (integrable_const _) hS_int, hS_eq]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith)
        (integral_nonneg_of_ae hD_nn))
  have hcard_ne : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  filter_upwards [hD_zero] with ω hω; dsimp only [D, Pi.zero_apply] at hω
  rw [show ∑ i ∈ s, X i ω = (s.card : ℝ) by linarith, div_self hcard_ne]

/-- **Super-uniformity of `hoeffdingKLPValue`** for nonempty `s` and `u ∈ [0, 1]`. -/
theorem measureReal_hoeffdingKLPValue_le (hIndep : iIndepFun X μ)
    {s : Finset ι} (hs : s.Nonempty) {α : unitInterval} (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : (s.card : ℝ) * (α : ℝ) ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    μ.real {ω | hoeffdingKLPValue ((∑ i ∈ s, X i ω) / (s.card : ℝ)) (α : ℝ) s.card ≤ u} ≤ u := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  rcases hu1.eq_or_lt with rfl | hu_lt1
  · exact measureReal_le_one
  · set n : ℕ := s.card; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hs.card_pos
    let rHat : Ω → ℝ := fun ω ↦ (∑ i ∈ s, X i ω) / (n : ℝ)
    have hrHat_nn : ∀ᵐ ω ∂μ, 0 ≤ rHat ω := ((eventually_all_finset s).mpr hBdd).mono fun _ hω ↦
      div_nonneg (Finset.sum_nonneg fun i hi ↦ (hω i hi).1) hn_pos.le
    rcases α.2.1.eq_or_lt with hα0_eq | hα0
    · change μ.real {ω | hoeffdingKLPValue (rHat ω) (α : ℝ) n ≤ u} ≤ u
      rw [measureReal_eq_zero_of_ae_not (hrHat_nn.mono fun ω hr0 hmem ↦ by
        simp only [Set.mem_ofPred_eq] at hmem
        rw [← hα0_eq, hoeffdingKLPValue_of_le hr0 n] at hmem; linarith)]; exact hu0
    · rcases α.2.2.eq_or_lt with hα1_eq | hα1
      · have hmean1 : (s.card : ℝ) ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ := by simpa [hα1_eq] using hmean
        change μ.real {ω | hoeffdingKLPValue (rHat ω) (α : ℝ) n ≤ u} ≤ u
        rw [measureReal_eq_zero_of_ae_not ((ae_empMean_eq_one_of_sum_integral_ge_card hs hMeas
          hBdd hmean1).mono fun ω hr1 hmem ↦ by
            simp only [Set.mem_ofPred_eq] at hmem; change rHat ω = 1 at hr1
            rw [hr1, hα1_eq, hoeffdingKLPValue_of_le le_rfl n] at hmem; linarith)]; exact hu0
      · let f : ℝ → ℝ := fun q ↦ hoeffdingKLPValue q (α : ℝ) n
        have hf_mono : MonotoneOn f (Set.Ici 0) := monotoneOn_hoeffdingKLPValue hα0.le hα1 n
        have hf_strict : StrictMonoOn f (Set.Icc 0 (α : ℝ)) := fun q₁ hq₁ q₂ hq₂ hlt ↦ by
          dsimp only [f]
          rw [hoeffdingKLPValue_def, hoeffdingKLPValue_def, min_eq_left hq₁.2, min_eq_left hq₂.2]
          exact Real.exp_lt_exp.mpr
            (by nlinarith [InformationTheory.strictAntiOn_binaryKLDiv_left hα0 hα1 hq₁ hq₂ hlt])
        have hf_cont : ContinuousOn f (Set.Icc 0 (α : ℝ)) :=
          (Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := -(n : ℝ))).mul
            (InformationTheory.continuousOn_binaryKLDiv_left hα0 hα1))).congr fun q hq ↦ by
              simp [f, hoeffdingKLPValue_def, min_eq_left hq.2]
        have hfα : f (α : ℝ) = 1 := hoeffdingKLPValue_of_le le_rfl n
        by_cases hu_lt_f0 : u < f 0
        · change μ.real {ω | f (rHat ω) ≤ u} ≤ u
          rw [measureReal_eq_zero_of_ae_not (hrHat_nn.mono fun ω hr0 hmem ↦ by
            linarith [hf_mono (le_rfl : (0 : ℝ) ≤ 0) hr0 hr0, Set.mem_ofPred_eq.mp hmem])]
          exact hu0
        · obtain ⟨q₀, hq₀_mem, hfq₀⟩ :=
            intermediate_value_Icc hα0.le hf_cont ⟨le_of_not_gt hu_lt_f0, hfα.symm ▸ hu_lt1.le⟩
          have hcongr : ({ω | f (rHat ω) ≤ u} : Set Ω) =ᵐ[μ]
              {ω | ∑ i ∈ s, X i ω ≤ q₀ * (n : ℝ)} := by
            filter_upwards [hrHat_nn] with ω hω; simp only [← div_le_iff₀ hn_pos]
            refine ⟨fun hfu ↦ ?_, fun hrq ↦ (hf_mono hω (hω.trans hrq) hrq).trans_eq hfq₀⟩
            by_contra hgt; push Not at hgt
            by_cases hrα : rHat ω ≤ (α : ℝ)
            · linarith [hf_strict hq₀_mem ⟨hω, hrα⟩ hgt]
            · linarith [hoeffdingKLPValue_of_le (le_of_not_ge hrα) n, Set.mem_ofPred_eq.mp hfu]
          change μ.real {ω | f (rHat ω) ≤ u} ≤ u; rw [measureReal_congr hcongr]
          have hkl :=
            PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv
              hIndep hMeas hBdd hα0 hα1 hmean hq₀_mem.1 hq₀_mem.2
          refine hkl.trans_eq ?_
          rw [← hfq₀]; simp [f, hoeffdingKLPValue_def, min_eq_left hq₀_mem.2, n]

/-- **Super-uniformity of `bentkusPValue`** on `u ∈ [0, 1]`. -/
theorem measureReal_bentkusPValue_le (hIndep : iIndepFun X μ) {s : Finset ι} {α : unitInterval}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : (s.card : ℝ) * (α : ℝ) ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    μ.real {ω | bentkusPValue ((∑ i ∈ s, X i ω) / (s.card : ℝ)) α s.card ≤ u} ≤ u := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have he_gt1 : (1 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have hemp : {ω : Ω | bentkusPValue ((∑ i ∈ (∅ : Finset ι), X i ω) / ((∅ : Finset ι).card : ℝ))
        α (∅ : Finset ι).card ≤ u} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        Finset.card_empty, Nat.cast_zero, bentkusPValue_def, zero_mul, Nat.ceil_zero,
        binomial_zero]
      rw [show (Measure.dirac (0 : ℕ)).real (Set.Iic 0) = 1 by simp [Measure.real], mul_one]
      exact hu1.trans_lt he_gt1
    rw [hemp, measureReal_empty]; exact hu0
  · set n : ℕ := s.card; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hbin_ge_n : ∀ m : ℕ, n ≤ m → Bin(n, α).real (Set.Iic m) = 1 := fun m hm ↦ by
      have hcongr : (Set.Iic m : Set ℕ) =ᵐ[Bin(n, α)] Set.univ :=
        (ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, α)))).mono
          fun r hr ↦ ⟨fun _ ↦ Set.mem_univ r, fun _ ↦ (id hr).trans hm⟩
      rw [measureReal_congr hcongr, probReal_univ]
    classical
    let Sok : Finset ℕ :=
      (Finset.Iic n).filter fun k ↦ Real.exp 1 * Bin(n, α).real (Set.Iic k) ≤ u
    have hmem_Sok : ∀ m : ℕ, Real.exp 1 * Bin(n, α).real (Set.Iic m) ≤ u ↔ m ∈ Sok := fun m ↦ by
      simp only [Sok, Finset.mem_filter, Finset.mem_Iic]
      refine ⟨fun hle ↦ ⟨?_, hle⟩, fun h ↦ h.2⟩
      by_contra hgt; rw [hbin_ge_n m (lt_of_not_ge hgt).le, mul_one] at hle; linarith
    rcases Sok.eq_empty_or_nonempty with hSok_emp | hSok_ne
    · have hemp : {ω : Ω | bentkusPValue ((∑ i ∈ s, X i ω) / (n : ℝ)) α n ≤ u} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          bentkusPValue_def, mul_div_cancel₀ _ hn_pos.ne', hmem_Sok, hSok_emp]
        exact Finset.notMem_empty _
      change μ.real {ω | bentkusPValue ((∑ i ∈ s, X i ω) / (n : ℝ)) α n ≤ u} ≤ u
      rw [hemp, measureReal_empty]; exact hu0
    · let kMax : ℕ := Sok.max' hSok_ne
      have hsub : {ω : Ω | bentkusPValue ((∑ i ∈ s, X i ω) / (n : ℝ)) α n ≤ u} ⊆
          {ω : Ω | ∑ i ∈ s, X i ω ≤ (kMax : ℝ)} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, bentkusPValue_def, mul_div_cancel₀ _ hn_pos.ne'] at hω ⊢
        exact (Nat.le_ceil _).trans (by exact_mod_cast Sok.le_max' _ ((hmem_Sok _).mp hω))
      exact (measureReal_mono hsub).trans
        ((hIndep.measureReal_sum_le_le_exp_one_mul_binomial_Iic hMeas hBdd hmean kMax).trans
          (Finset.mem_filter.mp (Sok.max'_mem hSok_ne)).2)

/-- **Exact finite-sample super-uniformity of `hoeffdingBentkusPValue`** without union-bound
loss. -/
theorem measureReal_hoeffdingBentkusPValue_le (hIndep : iIndepFun X μ)
    {s : Finset ι} (hs : s.Nonempty) {α : unitInterval} (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : (s.card : ℝ) * (α : ℝ) ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    μ.real {ω | hoeffdingBentkusPValue ((∑ i ∈ s, X i ω) / (s.card : ℝ)) α s.card ≤ u} ≤ u := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  rcases α.2.2.eq_or_lt with hα1_eq | hα1
  · rcases hu1.eq_or_lt with rfl | hu_lt1
    · exact measureReal_le_one
    · have hmean1 : (s.card : ℝ) ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ := by simpa [hα1_eq] using hmean
      rw [measureReal_eq_zero_of_ae_not ((ae_empMean_eq_one_of_sum_integral_ge_card hs hMeas hBdd
        hmean1).mono fun ω hr1 hmem ↦ by
          simp only [Set.mem_ofPred_eq] at hmem
          rw [hr1, hoeffdingBentkusPValue_def, hα1_eq,
            hoeffdingKLPValue_of_le le_rfl s.card] at hmem
          have hself : (1 : ℝ) ≤ Bin(s.card, α).real (Set.Iic s.card) :=
            (by rw [binomial_real_self, hα1_eq, one_pow] :
              (1 : ℝ) = Bin(s.card, α).real {s.card}).trans_le
              (measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl)))
          have hbent_ge1 : (1 : ℝ) ≤ bentkusPValue 1 α s.card := by
            rw [bentkusPValue_def, mul_one, Nat.ceil_natCast]
            exact (Real.one_le_exp zero_le_one).trans
              (le_mul_of_one_le_right (Real.exp_pos 1).le hself)
          rw [min_eq_left hbent_ge1] at hmem; linarith)]; exact hu0
  · let rHat : Ω → ℝ := fun ω ↦ (∑ i ∈ s, X i ω) / (s.card : ℝ)
    have hrHat_nn : ∀ᵐ ω ∂μ, rHat ω ∈ Set.Ici (0 : ℝ) :=
      ((eventually_all_finset s).mpr hBdd).mono fun _ hω ↦
        div_nonneg (Finset.sum_nonneg fun i hi ↦ (hω i hi).1) (Nat.cast_nonneg _)
    let f₁ : ℝ → ℝ := fun r ↦ hoeffdingKLPValue r (α : ℝ) s.card
    let f₂ : ℝ → ℝ := fun r ↦ bentkusPValue r α s.card
    have hae_sub : ∀ f : ℝ → ℝ,
        ({r ∈ Set.Ici (0 : ℝ) | min (f₁ r) (f₂ r) ≤ u} = {r ∈ Set.Ici (0 : ℝ) | f r ≤ u}) →
          ({ω | hoeffdingBentkusPValue (rHat ω) α s.card ≤ u} : Set Ω) =ᵐ[μ]
            {ω | f (rHat ω) ≤ u} := fun f heq ↦ hrHat_nn.mono fun ω hω ↦ by
      have hmem := Set.ext_iff.mp heq (rHat ω)
      simp only [Set.mem_ofPred_eq, hoeffdingBentkusPValue_def] at hmem ⊢
      exact ⟨fun h ↦ (hmem.mp ⟨hω, h⟩).2, fun h ↦ (hmem.mpr ⟨hω, h⟩).2⟩
    change μ.real {ω | hoeffdingBentkusPValue (rHat ω) α s.card ≤ u} ≤ u
    rcases sublevel_min_eq_or (monotoneOn_hoeffdingKLPValue α.2.1 hα1 s.card)
        ((monotone_bentkusPValue α s.card).monotoneOn _) u with h1 | h2
    · rw [measureReal_congr (hae_sub f₁ h1)]
      exact hIndep.measureReal_hoeffdingKLPValue_le hs hMeas hBdd hmean hu0 hu1
    · rw [measureReal_congr (hae_sub f₂ h2)]
      exact hIndep.measureReal_bentkusPValue_le hMeas hBdd hmean hu0 hu1

end iIndepFun

/-- **Non-vacuity and sharpness witness** for Bentkus tail bounds and Hoeffding–Bentkus `p`-values
on `Fin 2 → ℕ`. -/
theorem exists_nontrivial_bentkus_pValue_witness :
    ∃ (α : unitInterval),
      let μ : Measure (Fin 2 → ℕ) := Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, α)
      let X : Fin 2 → (Fin 2 → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
      Nontrivial (Fin 2 → ℕ) ∧ (α : ℝ) = 1 / 2 ∧ iIndepFun X μ ∧
        hoeffdingBentkusPValue 0 α 2 = 1 / 4 ∧ 0 < hoeffdingBentkusPValue 0 α 2 ∧
        hoeffdingBentkusPValue 0 α 2 < bentkusPValue 0 α 2 ∧
        μ.real {ω | (2 : ℝ) ≤ ∑ i : Fin 2, X i ω} ≤ Real.exp 1 * Bin(2, α).real (Set.Ici 2) ∧
        0 < μ.real {ω | hoeffdingBentkusPValue ((∑ i : Fin 2, X i ω) / 2) α 2 ≤ 1 / 4} ∧
        μ.real {ω | hoeffdingBentkusPValue ((∑ i : Fin 2, X i ω) / 2) α 2 ≤ 1 / 4} = 1 / 4 := by
  let α : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure (Fin 2 → ℕ) := Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, α)
  let X : Fin 2 → (Fin 2 → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
  have hnt : Nontrivial (Fin 2 → ℕ) := inferInstance
  have hα_val : (α : ℝ) = 1 / 2 := rfl
  have hindep : iIndepFun X μ := by
    simpa [X, μ, Function.comp_def] using
      (iIndepFun_eval_pi_bernoulliMeasure (Fin 2) α).comp
        (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin 2)), AEMeasurable (X i) μ := fun i _ ↦
    (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin 2 ↦ α) i).aemeasurable
  have hbdd : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ by
      have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin 2 ↦ α) i
      have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
        measurableSet_setOfPred.mp isClosed_Icc.measurableSet
      rw [hlaw.ae_iff hm, ae_iff]
      exact bernoulliMeasure_apply_of_notMem_of_notMem α isClosed_Icc.measurableSet.compl
        (by simp) (by simp)
  have hmean : (∑ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, X i ω ∂μ) = (2 : ℝ) * (α : ℝ) := by
    have hcoord : ∀ i : Fin 2, ∫ ω, X i ω ∂μ = (α : ℝ) := fun i ↦
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
        (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin 2 ↦ α) i)
    simp [hcoord]
  have hsum_law : HasLaw (fun ω : Fin 2 → ℕ ↦ ∑ i : Fin 2, ω i) Bin(2, α) μ := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin 2) α
  have hlow0 : μ.real {ω | ∑ i : Fin 2, X i ω ≤ (0 : ℝ) * (2 : ℝ)} = 1 / 4 := by
    have hpred : {ω : Fin 2 → ℕ | ∑ i : Fin 2, X i ω ≤ (0 : ℝ) * (2 : ℝ)} =
        {ω : Fin 2 → ℕ | ∑ i : Fin 2, ω i = 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, X, ← Nat.cast_sum, zero_mul]
      constructor
      · intro h; exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
      · intro h; rw [h]; simp
    rw [hpred, hsum_law.measureReal_eq (p := fun k : ℕ ↦ k = 0) (measurableSet_singleton 0)]
    change Bin(2, α).real ({0} : Set ℕ) = 1 / 4
    rw [binomial_real_zero, hα_val]; norm_num
  have hhb0 : hoeffdingBentkusPValue 0 α 2 = 1 / 4 := by
    rw [hoeffdingBentkusPValue_zero_left, hα_val]; norm_num
  have hlt_bent0 : hoeffdingBentkusPValue 0 α 2 < bentkusPValue 0 α 2 := by
    rw [hhb0, bentkusPValue_def, mul_zero, Nat.ceil_zero,
      show (Set.Iic 0 : Set ℕ) = {0} from Set.ext fun _ ↦ by simp, binomial_real_zero, hα_val]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hup := hindep.measureReal_sum_ge_le_exp_one_mul_binomial_Ici (s := Finset.univ)
    hmeas hbdd (by simpa [Finset.card_fin] using hmean.le) 2
  have hsuper_le :
      μ.real {ω | hoeffdingBentkusPValue ((∑ i : Fin 2, X i ω) / 2) α 2 ≤ 1 / 4} ≤ 1 / 4 := by
    simpa [Finset.card_fin] using
      hindep.measureReal_hoeffdingBentkusPValue_le (s := Finset.univ) Finset.univ_nonempty
        hmeas hbdd (by simpa [Finset.card_fin] using hmean.ge) (by norm_num) (by norm_num)
  have hsuper_eq :
      μ.real {ω | hoeffdingBentkusPValue ((∑ i : Fin 2, X i ω) / 2) α 2 ≤ 1 / 4} = 1 / 4 := by
    refine le_antisymm hsuper_le (hlow0.symm.trans_le (measureReal_mono fun ω hω ↦ ?_))
    simp only [Set.mem_ofPred_eq, zero_mul] at hω ⊢
    rw [le_antisymm hω (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (ω i)), zero_div, hhb0]
  exact ⟨α, hnt, hα_val, hindep, hhb0, by rw [hhb0]; norm_num, hlt_bent0,
    by simpa [Finset.card_fin] using hup, by rw [hsuper_eq]; norm_num, hsuper_eq⟩

end ProbabilityTheory
