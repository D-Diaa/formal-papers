module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import PaperLib.NumberTheory.Multiplicative.Pretentious.PrimeZetaBound
public import PaperLib.NumberTheory.Multiplicative.Pretentious.TopFreqSupport

/-!
# Top-Frequency `𝒯₂` Bound via Ramaré Decomposition and Halász–Montgomery

Defines the top-frequency geometric prime decomposition scales (`topP`, `topQ`, `topDelta`,
`topR`, `topV`, `topPset`) and proves `exists_sum_dyadicDirichletPoly_top_T2_le`:
on any 1-well-spaced `𝒯₂ ⊆ [-X, X]` with `𝒯₂.card ≤ X^{1/10}` where every geometric prime
polynomial `P_v(t)` (`v < topV X`) is `≤ (log X)^{-10}`, the mean square of
`dyadicDirichletPoly f X t` over `𝒯₂` is `≤ ε`.
-/

public section

open Filter Topology Complex Real MeasureTheory ArithmeticFunction
open scoped FourierTransform

namespace PaperLib.Pretentious

/-! ### Common Top-Frequency Scale Parameters -/

/-- Lower prime scale `P_top(X) = exp ((log X)^{39/40})`. -/
noncomputable def topP (X : ℝ) : ℝ := Real.exp ((Real.log X) ^ (39 / 40 : ℝ))

/-- Upper prime scale `Q_top(X) = X^{1/10}`. -/
noncomputable def topQ (X : ℝ) : ℝ := X ^ (1 / 10 : ℝ)

/-- Geometric step width `δ_top(X) = 1 / log X`. -/
noncomputable def topDelta (X : ℝ) : ℝ := 1 / Real.log X

/-- `v`-th geometric scale `R_v(X) = P_top(X) * (1 + δ_top(X))^v`. -/
noncomputable def topR (X : ℝ) (v : ℕ) : ℝ := topP X * (1 + topDelta X) ^ v

/-- Number of geometric intervals covering `(P_top(X), Q_top(X)]`. -/
noncomputable def topV (X : ℝ) : ℕ :=
  ⌈Real.log (topQ X / topP X) / Real.log (1 + topDelta X)⌉₊

/-- Primes in the `v`-th geometric interval `(R_v(X), min ((1 + δ_top(X)) * R_v(X)) Q_top(X)]`. -/
noncomputable def topPset (X : ℝ) (v : ℕ) : Finset ℕ :=
  Pretentious.primesInRange (topR X v) (min ((1 + topDelta X) * topR X v) (topQ X))

theorem topP_def (X : ℝ) : topP X = Real.exp ((Real.log X) ^ (39 / 40 : ℝ)) := by rfl

theorem topQ_def (X : ℝ) : topQ X = X ^ (1 / 10 : ℝ) := by rfl

theorem topDelta_def (X : ℝ) : topDelta X = 1 / Real.log X := by rfl

theorem topR_def (X : ℝ) (v : ℕ) : topR X v = topP X * (1 + topDelta X) ^ v := by rfl

@[simp]
theorem topR_zero (X : ℝ) : topR X 0 = topP X := by simp [topR]

theorem topV_def (X : ℝ) :
    topV X = ⌈Real.log (topQ X / topP X) / Real.log (1 + topDelta X)⌉₊ := by rfl

theorem topPset_def (X : ℝ) (v : ℕ) :
    topPset X v =
      Pretentious.primesInRange (topR X v) (min ((1 + topDelta X) * topR X v) (topQ X)) := by rfl

/-- Eventual asymptotic inequalities for `topP`, `topQ`, and `topV`. -/
theorem topP_le_topQ_eventually :
    ∀ᶠ X : ℝ in atTop,
      100 ≤ X ∧ 4 ≤ topP X ∧ topP X < topQ X ∧
      (topV X : ℝ) ≤ 2 * (Real.log X) ^ 2 ∧
      Real.exp ((Real.log X) ^ (19 / 20 : ℝ)) ≤ topP X := by
  have h1 : Tendsto (fun X : ℝ ↦ (Real.log X) ^ (39 / 40 : ℝ) / Real.log X) atTop (nhds 0) := by
    have hpow : Tendsto (fun u : ℝ ↦ u ^ (-(1 / 40 : ℝ))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    refine (hpow.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hlog_pos : 0 < Real.log X := Real.log_pos hX
    dsimp only [Function.comp_apply]
    rw [show (-(1 / 40 : ℝ)) = (39 / 40 : ℝ) - 1 by norm_num, Real.rpow_sub hlog_pos,
      Real.rpow_one]
  have h2 : Tendsto (fun X : ℝ ↦ Real.log X) atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (1000 : ℝ),
    h1.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 20 by norm_num)),
    h2.eventually_ge_atTop (10 : ℝ)] with X hX1000 hrat hlog10
  have hlog_pos : 0 < Real.log X := by linarith
  have hlogP : (Real.log X) ^ (39 / 40 : ℝ) < (1 / 20 : ℝ) * Real.log X :=
    (div_lt_iff₀ hlog_pos).mp hrat
  have hP_ge4 : 4 ≤ topP X := by
    unfold topP
    have hpow_ge : (2 : ℝ) ≤ (Real.log X) ^ (39 / 40 : ℝ) := by
      have h1 : (2 : ℝ) ^ (40 / 39 : ℝ) ≤ Real.log X := by
        calc (2 : ℝ) ^ (40 / 39 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          _ = 4 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
          _ ≤ Real.log X := by linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 39 / 40 by norm_num)
      rw [← Real.rpow_mul zero_le_two] at h2; norm_num at h2; exact h2
    calc (4 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp ((Real.log X) ^ (39 / 40 : ℝ)) := Real.exp_le_exp.mpr hpow_ge
  have hP_lt_Q : topP X < topQ X := by
    unfold topP topQ
    rw [← Real.exp_log (Real.rpow_pos_of_pos (by linarith) (1 / 10 : ℝ)),
      Real.log_rpow (by linarith)]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hV_le : (topV X : ℝ) ≤ 2 * (Real.log X) ^ 2 := by
    unfold topV topDelta
    have hδ_pos : 0 < 1 / Real.log X := by positivity
    have hδ_le1 : 1 / Real.log X ≤ 1 / 10 := by
      rw [div_le_div_iff₀ hlog_pos (by norm_num)]; linarith
    have hlog1d_ge : 1 / (2 * Real.log X) ≤ Real.log (1 + 1 / Real.log X) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / Real.log X by positivity)
      have h2 : 1 - (1 + 1 / Real.log X)⁻¹ = (1 / Real.log X) / (1 + 1 / Real.log X) := by
        field_simp [(show 1 + 1 / Real.log X ≠ 0 by positivity)]
        ring
      rw [h2] at h1
      have h3 : 1 / (2 * Real.log X) ≤ (1 / Real.log X) / (1 + 1 / Real.log X) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
          show (1 / Real.log X) * (2 * Real.log X) = 2 by field_simp [hlog_pos.ne']]
        linarith
      exact h3.trans h1
    have hlog_qp : Real.log (topQ X / topP X) ≤ Real.log X / 2 := by
      rw [Real.log_div (by unfold topQ; positivity) (by unfold topP; exact (Real.exp_pos _).ne')]
      unfold topQ topP
      rw [Real.log_rpow (by linarith), Real.log_exp]
      have hnn : 0 ≤ (Real.log X) ^ (39 / 40 : ℝ) := Real.rpow_nonneg hlog_pos.le _
      linarith
    have hdiv_le : Real.log (topQ X / topP X) / Real.log (1 + 1 / Real.log X) ≤
        (Real.log X) ^ 2 := by
      have hlog_qp_nn : 0 ≤ Real.log (topQ X / topP X) :=
        Real.log_nonneg ((one_le_div (by unfold topP; exact Real.exp_pos _)).mpr hP_lt_Q.le)
      calc Real.log (topQ X / topP X) / Real.log (1 + 1 / Real.log X)
          ≤ (Real.log X / 2) / (1 / (2 * Real.log X)) :=
            div_le_div₀ (by linarith) hlog_qp (by positivity) hlog1d_ge
        _ = (Real.log X) ^ 2 := by field_simp [hlog_pos.ne']
    have hceil := Nat.ceil_lt_add_one (div_nonneg
      (Real.log_nonneg ((one_le_div (by unfold topP; exact Real.exp_pos _)).mpr hP_lt_Q.le))
      (Real.log_pos (show 1 < 1 + 1 / Real.log X by linarith)).le)
    nlinarith
  have h1920 : Real.exp ((Real.log X) ^ (19 / 20 : ℝ)) ≤ topP X := by
    unfold topP
    exact Real.exp_le_exp.mpr
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  exact ⟨by linarith, hP_ge4, hP_lt_Q, hV_le, h1920⟩

private lemma topPset_biUnion_eq {X : ℝ} (hX : 10 ≤ X) (hPQ : topP X < topQ X) :
    (Finset.range (topV X)).biUnion (topPset X) =
      Pretentious.primesInRange (topP X) (topQ X) := by
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hδ_pos : 0 < topDelta X := by unfold topDelta; positivity
  have h1d_gt1 : 1 < 1 + topDelta X := by linarith
  have hP_pos : 0 < topP X := by unfold topP; exact Real.exp_pos _
  have hQ_le_RV : topQ X ≤ topR X (topV X) := by
    unfold topR topV
    have h1 : Real.log (topQ X / topP X) / Real.log (1 + topDelta X) ≤
        ((⌈Real.log (topQ X / topP X) / Real.log (1 + topDelta X)⌉₊ : ℕ) : ℝ) :=
      Nat.le_ceil _
    have h2 : Real.log (topQ X / topP X) ≤
        ((⌈Real.log (topQ X / topP X) / Real.log (1 + topDelta X)⌉₊ : ℕ) : ℝ) *
          Real.log (1 + topDelta X) :=
      (div_le_iff₀ (Real.log_pos h1d_gt1)).mp h1
    rw [← Real.log_pow] at h2
    have h3 : topQ X / topP X ≤ (1 + topDelta X) ^ ⌈Real.log (topQ X / topP X) /
        Real.log (1 + topDelta X)⌉₊ := by
      have hexp := Real.exp_le_exp.mpr h2
      rwa [Real.exp_log (div_pos (hP_pos.trans hPQ) hP_pos),
        Real.exp_log (pow_pos (by linarith) _)] at hexp
    exact ((div_le_iff₀ hP_pos).mp h3).trans_eq (mul_comm _ _)
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_range, topPset, Pretentious.mem_primesInRange]
  constructor
  · rintro ⟨v, _, hpr, hlo, hhi⟩
    have hRv_ge : topP X ≤ topR X v := by
      unfold topR; exact le_mul_of_one_le_right hP_pos.le (one_le_pow₀ h1d_gt1.le)
    exact ⟨hpr, hRv_ge.trans_lt hlo, hhi.trans (min_le_right _ _)⟩
  · rintro ⟨hpr, hlo, hhi⟩
    have hp_lt_RV : (p : ℝ) ≤ topR X (topV X) := hhi.trans hQ_le_RV
    have hex : ∃ v : ℕ, (p : ℝ) ≤ topR X v := ⟨topV X, hp_lt_RV⟩
    classical
    set w := Nat.find hex
    have hw_le : (p : ℝ) ≤ topR X w := Nat.find_spec hex
    have hw_pos : 0 < w := by
      by_contra h0
      have hw0 : w = 0 := by omega
      rw [hw0, topR, pow_zero, mul_one] at hw_le
      linarith
    have hprev : topR X (w - 1) < (p : ℝ) := by
      by_contra hnot; push Not at hnot
      exact Nat.find_min hex (show w - 1 < w by omega) hnot
    have hw_lt_V : w - 1 < topV X := by
      have hw_le_V : w ≤ topV X := Nat.find_min' hex hp_lt_RV
      omega
    refine ⟨w - 1, hw_lt_V, hpr, hprev, le_min ?_ hhi⟩
    have hstep : (1 + topDelta X) * topR X (w - 1) = topR X w := by
      calc (1 + topDelta X) * topR X (w - 1)
          = topP X * ((1 + topDelta X) ^ (w - 1) * (1 + topDelta X)) := by unfold topR; ring
        _ = topP X * (1 + topDelta X) ^ ((w - 1) + 1) := by rw [← pow_succ]
        _ = topR X w := by rw [show (w - 1) + 1 = w by omega]; rfl
    rw [hstep]; exact hw_le

private lemma topPset_pairwiseDisjoint {X : ℝ} (hX : 10 ≤ X) :
    (Set.range (fun i : Fin (topV X) ↦ (i : ℕ))).PairwiseDisjoint (topPset X) := by
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have h1d_gt1 : 1 < 1 + topDelta X := by unfold topDelta; linarith [div_pos one_pos hlog_pos]
  have hP_pos : 0 < topP X := by unfold topP; exact Real.exp_pos _
  intro a _ b _ hab
  refine Finset.disjoint_left.mpr fun p ha hb ↦ ?_
  rw [topPset, Pretentious.mem_primesInRange] at ha hb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hle : (1 + topDelta X) * topR X a ≤ topR X b := by
      unfold topR
      rw [mul_comm (1 + topDelta X), mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1d_gt1.le (by omega)) hP_pos.le
    linarith [ha.2.2.trans (min_le_left _ _), hb.2.1]
  · have hle : (1 + topDelta X) * topR X b ≤ topR X a := by
      unfold topR
      rw [mul_comm (1 + topDelta X), mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1d_gt1.le (by omega)) hP_pos.le
    linarith [hb.2.2.trans (min_le_left _ _), ha.2.1]

private lemma topPset_disjoint_range {X : ℝ} (hX : 10 ≤ X) :
    (↑(Finset.range (topV X)) : Set ℕ).PairwiseDisjoint (topPset X) := by
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have h1d_gt1 : 1 < 1 + topDelta X := by unfold topDelta; linarith [div_pos one_pos hlog_pos]
  have hP_pos : 0 < topP X := by unfold topP; exact Real.exp_pos _
  intro a _ b _ hab
  refine Finset.disjoint_left.mpr fun p ha hb ↦ ?_
  rw [topPset, Pretentious.mem_primesInRange] at ha hb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hle : (1 + topDelta X) * topR X a ≤ topR X b := by
      unfold topR
      rw [mul_comm (1 + topDelta X), mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1d_gt1.le (by omega)) hP_pos.le
    linarith [ha.2.2.trans (min_le_left _ _), hb.2.1]
  · have hle : (1 + topDelta X) * topR X b ≤ topR X a := by
      unfold topR
      rw [mul_comm (1 + topDelta X), mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1d_gt1.le (by omega)) hP_pos.le
    linarith [hb.2.2.trans (min_le_left _ _), ha.2.1]

/-! ### Section 1: `𝒯₂` Bound via Ramaré Decomposition and Halász–Montgomery -/

private lemma card_divisors_filter_le_succ {Pset : Finset ℕ} (hP : ∀ p ∈ Pset, p.Prime)
    {n p : ℕ} (hp : p ∈ Pset) (hpn : p ∣ n) :
    (Pset.filter (· ∣ n)).card ≤ (Pset.filter (· ∣ n / p)).card + 1 := by
  have hsub : Pset.filter (· ∣ n) ⊆ insert p (Pset.filter (· ∣ n / p)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqP, hqn⟩
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases hqp : q = p
    · exact Or.inl hqp
    · right
      refine ⟨hqP, ?_⟩
      have hqpr : q.Prime := hP q hqP
      have hppr : p.Prime := hP p hp
      have hmul : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpn]
      rcases hqpr.dvd_mul.mp hmul with hq_p | hq_div
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqpr hppr).mp hq_p) hqp
      · exact hq_div
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma card_divisors_filter_eq_succ_of_not_sq {Pset : Finset ℕ} (hP : ∀ p ∈ Pset, p.Prime)
    {n p : ℕ} (hp : p ∈ Pset) (hpn : p ∣ n) (hnsq : ¬ p ^ 2 ∣ n) :
    (Pset.filter (· ∣ n)).card = (Pset.filter (· ∣ n / p)).card + 1 := by
  have heq : Pset.filter (· ∣ n) = insert p (Pset.filter (· ∣ n / p)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hqP, hqn⟩
      by_cases hqp : q = p
      · exact Or.inl hqp
      · right; refine ⟨hqP, ?_⟩
        have hqpr : q.Prime := hP q hqP
        have hppr : p.Prime := hP p hp
        have hmul : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpn]
        rcases hqpr.dvd_mul.mp hmul with hq_p | hq_div
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hqpr hppr).mp hq_p) hqp
        · exact hq_div
    · rintro (rfl | ⟨hqP, hqdiv⟩)
      · exact ⟨hp, hpn⟩
      · exact ⟨hqP, hqdiv.trans (Nat.div_dvd_of_dvd hpn)⟩
  have hnot : p ∉ Pset.filter (· ∣ n / p) := by
    rw [Finset.mem_filter]; rintro ⟨_, hpd⟩
    apply hnsq
    rcases hpd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
    rw [h1, hk]; ring
  rw [heq, Finset.card_insert_of_notMem hnot]

private lemma card_sq_divisible_Ioc_le {Pset : Finset ℕ} (hP : ∀ p ∈ Pset, p.Prime)
    {P : ℝ} (hP_ge2 : 2 ≤ P) (hP_lo : ∀ p ∈ Pset, P < (p : ℝ)) (A B : ℕ) :
    (((Finset.Ioc A B).filter (fun n ↦ ∃ p ∈ Pset, p ^ 2 ∣ n)).card : ℝ) ≤
      (B : ℝ) * (2 / P) := by
  classical
  have hsub : (Finset.Ioc A B).filter (fun n ↦ ∃ p ∈ Pset, p ^ 2 ∣ n) ⊆
      Pset.biUnion (fun p ↦ (Finset.Icc 1 B).filter (fun n ↦ p ^ 2 ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, p, hp, hdiv⟩
    rw [Finset.mem_Ioc] at hnI
    exact Finset.mem_biUnion.mpr ⟨p, hp,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnI.2⟩, hdiv⟩⟩
  have hcard1 : (((Finset.Ioc A B).filter (fun n ↦ ∃ p ∈ Pset, p ^ 2 ∣ n)).card : ℝ) ≤
      ∑ p ∈ Pset, (((Finset.Icc 1 B).filter (fun n ↦ p ^ 2 ∣ n)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hper_p : ∀ p ∈ Pset, (((Finset.Icc 1 B).filter (fun n ↦ p ^ 2 ∣ n)).card : ℝ) ≤
      (B : ℝ) / (p : ℝ) ^ 2 := by
    intro p hp
    have hp_pos : 0 < p := (hP p hp).pos
    have hmul_sub : (Finset.Icc 1 B).filter (fun n ↦ p ^ 2 ∣ n) ⊆
        (Finset.Icc 1 (B / p ^ 2)).image (fun k ↦ p ^ 2 * k) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, k, rfl⟩
      rw [Finset.mem_Icc] at hnI
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra h0; have : k = 0 := by omega
        subst this; simp at hnI
      · exact Nat.le_div_iff_mul_le (pow_pos hp_pos 2) |>.mpr (by linarith [hnI.2])
    have hc : ((Finset.Icc 1 B).filter (fun n ↦ p ^ 2 ∣ n)).card ≤ B / p ^ 2 := by
      calc _ ≤ ((Finset.Icc 1 (B / p ^ 2)).image (fun k ↦ p ^ 2 * k)).card :=
            Finset.card_le_card hmul_sub
        _ ≤ (Finset.Icc 1 (B / p ^ 2)).card := Finset.card_image_le
        _ = B / p ^ 2 := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
    calc (((Finset.Icc 1 B).filter (fun n ↦ p ^ 2 ∣ n)).card : ℝ)
        ≤ ((B / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ (B : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (B : ℝ) / (p : ℝ) ^ 2 := by push_cast; rfl
  refine hcard1.trans ((Finset.sum_le_sum hper_p).trans ?_)
  rw [← Finset.sum_congr rfl fun p _ ↦ by rw [div_eq_mul_inv (B : ℝ) ((p : ℝ) ^ 2)],
    ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg B)
  -- Bound `∑_{p ∈ Pset} 1 / p^2 ≤ ∑_{m ∈ Icc ⌊P⌋₊ (max_p)} 1 / (m * (m - 1)) ≤ 2 / P`:
  set M : ℕ := Pset.sup id
  have hsubI : Pset ⊆ Finset.Icc (⌊P⌋₊ + 1) M := fun p hp ↦ by
    have hgt : ⌊P⌋₊ < p := (Nat.floor_lt (by linarith)).mpr (hP_lo p hp)
    have hle : p ≤ M := Finset.le_sup (f := id) hp
    exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
  have hsum_le : ∑ p ∈ Pset, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ m ∈ Finset.Icc (⌊P⌋₊ + 1) M, ((m : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ ↦ by positivity)
  refine hsum_le.trans ?_
  by_cases hM : M < ⌊P⌋₊ + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  push Not at hM
  have htele_pt : ∀ m ∈ Finset.Icc (⌊P⌋₊ + 1) M,
      ((m : ℝ) ^ 2)⁻¹ ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
    intro m hm
    have hm_ge2 : 2 ≤ m := by
      have : 2 ≤ ⌊P⌋₊ := Nat.le_floor (by norm_num; linarith)
      have := (Finset.mem_Icc.mp hm).1; omega
    have hm_ge2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hm1_cast,
      show 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) by
        field_simp [(show (m : ℝ) - 1 ≠ 0 by linarith), (show (m : ℝ) ≠ 0 by linarith)]; ring,
      inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)
  refine (Finset.sum_le_sum htele_pt).trans ?_
  have htele : ∑ m ∈ Finset.Icc (⌊P⌋₊ + 1) M, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
      1 / (⌊P⌋₊ : ℝ) - 1 / (M : ℝ) := by
    rw [show Finset.Icc (⌊P⌋₊ + 1) M = Finset.Ico (⌊P⌋₊ + 1) (M + 1) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    have hbij : ∑ m ∈ Finset.Ico (⌊P⌋₊ + 1) (M + 1), (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
        ∑ k ∈ Finset.Ico ⌊P⌋₊ M, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Ico] at hm₁ hm₂; omega
      · intro k hk; refine ⟨k + 1, ?_, by omega⟩; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro m hm; rw [Finset.mem_Ico] at hm; rw [show m - 1 + 1 = m by omega]
    rw [hbij]
    have hsub_sum := Finset.sum_Ico_sub (fun k : ℕ ↦ -(1 / (k : ℝ))) (by omega : ⌊P⌋₊ ≤ M)
    have hcongr : ∑ k ∈ Finset.Ico ⌊P⌋₊ M, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Ico ⌊P⌋₊ M, (-(1 / ((k + 1 : ℕ) : ℝ)) - -(1 / (k : ℝ))) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcongr, hsub_sum]; ring
  rw [htele]
  have hfl_ge : P / 2 ≤ (⌊P⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one P]
  have hM_nn : 0 ≤ 1 / (M : ℝ) := by positivity
  calc 1 / (⌊P⌋₊ : ℝ) - 1 / (M : ℝ) ≤ 1 / (⌊P⌋₊ : ℝ) := by linarith
    _ ≤ 1 / (P / 2) := div_le_div_of_nonneg_left zero_le_one (by linarith) hfl_ge
    _ = 2 / P := by ring

private noncomputable def topOmega (X : ℝ) (n : ℕ) : ℕ :=
  ((Pretentious.primesInRange (topP X) (topQ X)).filter (· ∣ n)).card

private def topInWin (X : ℝ) (p m : ℕ) : Prop :=
  ∃ v ∈ Finset.range (topV X), p ∈ topPset X v ∧
    m ∈ Finset.Ioc ⌊X / topR X v⌋₊ ⌊4 * X / topR X v⌋₊

private noncomputable def topWMain (X : ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ (Pretentious.primesInRange (topP X) (topQ X)).filter
    (fun p ↦ p ∣ n ∧ topInWin X p (n / p)), (1 : ℝ) / ((topOmega X (n / p) + 1 : ℕ) : ℝ)

private noncomputable def topBFree (X : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ := by
  classical
  exact if n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊ ∧
      ¬ Pretentious.hasPrimeFactorInRange (topP X) (topQ X) n then f n else 0

private noncomputable def topBDiff (X : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ := by
  classical
  exact f n * (((if n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊ ∧
      Pretentious.hasPrimeFactorInRange (topP X) (topQ X) n
    then (1 : ℝ) else 0) - topWMain X n : ℝ) : ℂ)

private noncomputable def topMv (X : ℝ) (f : ℕ → ℂ) (v : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Ioc ⌊X / topR X v⌋₊ ⌊4 * X / topR X v⌋₊,
    (f m / ((topOmega X m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))

private lemma top_T2_free_l2_le {X : ℝ} (hX1000 : 1000 ≤ X) (hP4 : 4 ≤ topP X)
    (hPQ : topP X < topQ X) (hlog10 : 10 ≤ Real.log X)
    (hA1 : 1 ≤ (1 / 40 : ℝ) * Real.log (Real.log X) - 10)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊, ‖topBFree X f n‖ ^ 2 ≤
      4 * X / ((1 / 40 : ℝ) * Real.log (Real.log X) - 10) +
        2 * (topQ X) ^ 2 / ((1 / 40 : ℝ) * Real.log (Real.log X) - 10) ^ 2 := by
  classical
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := by linarith
  set Pset := Pretentious.primesInRange (topP X) (topQ X)
  set I_dyad := Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊
  set E_free := I_dyad.filter
    (fun n : ℕ ↦ ¬ Pretentious.hasPrimeFactorInRange (topP X) (topQ X) n)
  have hsum_free : ∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊, ‖topBFree X f n‖ ^ 2 ≤
      (E_free.card : ℝ) := by
    have hterm : ∀ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊,
        ‖topBFree X f n‖ ^ 2 ≤ if n ∈ E_free then 1 else 0 := fun n _ ↦ by
      by_cases hmem : n ∈ I_dyad ∧ ¬ Pretentious.hasPrimeFactorInRange (topP X) (topQ X) n
      · have hmemE : n ∈ E_free := Finset.mem_filter.mpr hmem
        simp only [hmemE, ↓reduceIte]
        have hbf : topBFree X f n = f n := by
          unfold topBFree; split_ifs with h
          · rfl
          · exact absurd hmem h
        rw [hbf]; nlinarith [hf n, norm_nonneg (f n)]
      · have hnotE : n ∉ E_free := fun h ↦ hmem (Finset.mem_filter.mp h)
        simp only [hnotE, ↓reduceIte]
        have hbf : topBFree X f n = 0 := by
          unfold topBFree; split_ifs with h
          · exact absurd h hmem
          · rfl
        rw [hbf, norm_zero]; norm_num
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (fun n hn ↦ (Finset.mem_filter.mp hn).2)
  have hA_lo : (1 / 40 : ℝ) * Real.log (Real.log X) - 10 ≤ ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := by
    have hMM := (abs_le.mp (Pretentious.abs_sum_inv_primesInRange_sub_log_log_le
      (by linarith : (2 : ℝ) ≤ topP X) hPQ.le)).1
    have hlogQ : Real.log (topQ X) = (1 / 10 : ℝ) * Real.log X := by
      unfold topQ; exact Real.log_rpow hX_pos _
    have hlogP : Real.log (topP X) = (Real.log X) ^ (39 / 40 : ℝ) := by
      unfold topP; exact Real.log_exp _
    have hloglog_eq : Real.log (Real.log (topQ X)) - Real.log (Real.log (topP X)) =
        (1 / 40 : ℝ) * Real.log (Real.log X) - Real.log 10 := by
      rw [hlogQ, hlogP, Real.log_mul (by norm_num) hlog_pos.ne',
        Real.log_rpow hlog_pos, one_div, Real.log_inv]
      ring
    have hlog10_le : Real.log 10 ≤ 3 := by
      calc Real.log 10 ≤ Real.log (Real.exp 3) := by
            refine Real.log_le_log (by norm_num) ?_
            calc (10 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
              _ ≤ (Real.exp 1) ^ 3 :=
                  pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
              _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ = 3 := Real.log_exp 3
    have h30_le : 30 / Real.log (topP X) ≤ 7 := by
      have hlogP_ge : (5 : ℝ) ≤ Real.log (topP X) := by
        rw [hlogP]
        have h5_le : (5 : ℝ) ^ (40 / 39 : ℝ) ≤ Real.log X := by
          have h5_139 : (5 : ℝ) ^ (1 / 39 : ℝ) ≤ 2 := by
            have h1 : (5 : ℝ) ≤ (2 : ℝ) ^ (39 : ℝ) := by
              rw [show (39 : ℝ) = ((39 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
            have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 39 by norm_num)
            rw [← Real.rpow_mul zero_le_two] at h2; norm_num at h2; exact h2
          calc (5 : ℝ) ^ (40 / 39 : ℝ)
              = (5 : ℝ) ^ (1 : ℝ) * (5 : ℝ) ^ (1 / 39 : ℝ) := by
                rw [← Real.rpow_add (by norm_num)]; norm_num
            _ ≤ 5 * 2 := by rw [Real.rpow_one]; gcongr
            _ ≤ Real.log X := by linarith
        have h2 := Real.rpow_le_rpow (by positivity) h5_le (show (0 : ℝ) ≤ 39 / 40 by norm_num)
        rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hA_pos : 0 < ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := by linarith
  have hTK := Pretentious.card_noPrimeFactorInRange_le (X := X) (P := topP X) (Q := topQ X)
    (by linarith) (by unfold topQ; positivity) hA_pos
  set A₀ := (1 / 40 : ℝ) * Real.log (Real.log X) - 10
  refine (hsum_free.trans ?_).trans (hTK.trans ?_)
  · refine le_of_eq ?_
    congr 2; ext n; simp only [E_free, I_dyad, Finset.mem_filter]
  · have h1 : 4 * X / (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) ≤ 4 * X / A₀ :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) hA_lo
    have h2 : 2 * (topQ X) ^ 2 / (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) ^ 2 ≤
        2 * (topQ X) ^ 2 / A₀ ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by linarith))
        (pow_le_pow_left₀ (by linarith) hA_lo 2)
    linarith

private lemma top_T2_diff_l2_le {X : ℝ} (hX1000 : 1000 ≤ X) (hP4 : 4 ≤ topP X)
    (hPQ : topP X < topQ X) (hlog10 : 10 ≤ Real.log X) (hQ_small : topQ X ≤ X / 100)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊, ‖topBDiff X f n‖ ^ 2 ≤
      16 * X / topP X + 12 * topDelta X * X + 10 * topQ X + 4 := by
  classical
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := by linarith
  have hQ_pos : 0 < topQ X := by unfold topQ; positivity
  have hδ_pos : 0 < topDelta X := by unfold topDelta; positivity
  have hδ_le : topDelta X ≤ 1 / 10 := by
    unfold topDelta; rw [div_le_div_iff₀ hlog_pos (by norm_num)]; linarith
  set Pset := Pretentious.primesInRange (topP X) (topQ X)
  have hPset_pr : ∀ p ∈ Pset, p.Prime := fun p hp ↦ (Pretentious.mem_primesInRange.mp hp).1
  set I_big := Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊
  set I_dyad := Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊
  have hw_eq : ∀ n : ℕ, topWMain X n =
      ∑ p ∈ Pset.filter (fun p ↦ p ∣ n ∧ topInWin X p (n / p)),
        (1 : ℝ) / ((topOmega X (n / p) + 1 : ℕ) : ℝ) := fun n ↦ by
    unfold topWMain; congr 1
  have hw_bd : ∀ n : ℕ, 0 ≤ topWMain X n ∧ topWMain X n ≤ 1 := fun n ↦ by
    rw [hw_eq n]
    refine ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
    have hsub : Pset.filter (fun p ↦ p ∣ n ∧ topInWin X p (n / p)) ⊆ Pset.filter (· ∣ n) :=
      fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpP, hpn, _⟩
        exact Finset.mem_filter.mpr ⟨hpP, hpn⟩
    by_cases hemp : (Pset.filter (· ∣ n)).card = 0
    · have h0 : Pset.filter (fun p ↦ p ∣ n ∧ topInWin X p (n / p)) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((Finset.card_le_card hsub).trans hemp.le))
      rw [h0, Finset.sum_empty]; exact zero_le_one
    · have hpos : (0 : ℝ) < (topOmega X n : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hemp)
      have hterm : ∀ p ∈ Pset.filter (fun p ↦ p ∣ n ∧ topInWin X p (n / p)),
          (1 : ℝ) / ((topOmega X (n / p) + 1 : ℕ) : ℝ) ≤ 1 / (topOmega X n : ℝ) := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpP, hpn, _⟩
        exact div_le_div_of_nonneg_left zero_le_one hpos
          (by exact_mod_cast card_divisors_filter_le_succ hPset_pr hpP hpn)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hle_c : ((Pset.filter (fun p ↦ p ∣ n ∧ topInWin X p (n / p))).card : ℝ) ≤
          (topOmega X n : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      calc _ ≤ (topOmega X n : ℝ) * (1 / (topOmega X n : ℝ)) :=
            mul_le_mul_of_nonneg_right hle_c (by positivity)
        _ = 1 := mul_one_div_cancel hpos.ne'
  set B_sq : Finset ℕ := I_big.filter (fun n ↦ ∃ p ∈ Pset, p ^ 2 ∣ n)
  set B_lo : Finset ℕ := Finset.Ioc ⌊X - topQ X⌋₊ ⌊(1 + topDelta X) * X + 2 * topQ X⌋₊
  set B_hi : Finset ℕ :=
    Finset.Ioc ⌊4 * X / (1 + topDelta X) - 2 * topQ X⌋₊ ⌊4 * (1 + topDelta X) * X⌋₊
  set B_bad : Finset ℕ := B_sq ∪ B_lo ∪ B_hi
  have hb_zero_outside : ∀ n ∈ I_big, n ∉ B_bad → topBDiff X f n = 0 := by
    intro n hnI hnot
    have hnot_sq : ¬ ∃ p ∈ Pset, p ^ 2 ∣ n := fun hex ↦
      hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, hex⟩)))
    have hnot_lo : n ∉ B_lo := fun h ↦
      hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnot_hi : n ∉ B_hi := fun h ↦
      hnot (Finset.mem_union_right _ h)
    have hwin_bounds : ∀ p ∈ Pset, p ∣ n → topInWin X p (n / p) →
        X - topQ X < (n : ℝ) ∧ (n : ℝ) ≤ 4 * (1 + topDelta X) * X := by
      intro p _ hpn ⟨v, _, hpv, hm⟩
      rcases Pretentious.mem_primesInRange.mp hpv with ⟨_, hRv_lt, hp_le⟩
      have hRv_pos : 0 < topR X v := by
        unfold topR
        exact mul_pos (by unfold topP; exact Real.exp_pos _) (pow_pos (by linarith) _)
      have hm_gt : X / topR X v < ((n / p : ℕ) : ℝ) :=
        (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hm).1
      have hm_le : ((n / p : ℕ) : ℝ) ≤ 4 * X / topR X v :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by positivity))
      have hn_eq : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hpn).symm
      rw [hn_eq]
      refine ⟨?_, ?_⟩
      · have h1 : X < (p : ℝ) * ((n / p : ℕ) : ℝ) := by
          calc X = topR X v * (X / topR X v) := by field_simp [hRv_pos.ne']
            _ < (p : ℝ) * ((n / p : ℕ) : ℝ) :=
              mul_lt_mul'' hRv_lt hm_gt hRv_pos.le (by positivity)
        linarith
      · calc (p : ℝ) * ((n / p : ℕ) : ℝ)
            ≤ ((1 + topDelta X) * topR X v) * (4 * X / topR X v) :=
              mul_le_mul (hp_le.trans (min_le_left _ _)) hm_le (by positivity) (by positivity)
          _ = 4 * (1 + topDelta X) * X := by field_simp [hRv_pos.ne']
    have hinterior : (1 + topDelta X) * X + 2 * topQ X < (n : ℝ) →
        (n : ℝ) ≤ 4 * X / (1 + topDelta X) - 2 * topQ X →
        ∀ p ∈ Pset, p ∣ n → topInWin X p (n / p) := by
      intro hlo hhi p hp hpn
      have hpU : p ∈ (Finset.range (topV X)).biUnion (topPset X) := by
        rwa [topPset_biUnion_eq (by linarith : 10 ≤ X) hPQ]
      rcases Finset.mem_biUnion.mp hpU with ⟨v, hv, hpv⟩
      rcases Pretentious.mem_primesInRange.mp hpv with ⟨hpr, hRv_lt, hp_le⟩
      have hRv_pos : 0 < topR X v := by
        unfold topR
        exact mul_pos (by unfold topP; exact Real.exp_pos _) (pow_pos (by linarith) _)
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hdiv_eq : ((n / p : ℕ) : ℝ) = (n : ℝ) / (p : ℝ) := by
        rw [eq_div_iff hp_pos.ne']; exact_mod_cast Nat.div_mul_cancel hpn
      refine ⟨v, hv, hpv, Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr ?_,
        (Nat.le_floor_iff (by positivity)).mpr ?_⟩⟩
      · rw [hdiv_eq, lt_div_iff₀ hp_pos]
        calc (X / topR X v) * (p : ℝ)
            ≤ (X / topR X v) * ((1 + topDelta X) * topR X v) :=
              mul_le_mul_of_nonneg_left (hp_le.trans (min_le_left _ _)) (by positivity)
          _ = (1 + topDelta X) * X := by field_simp [hRv_pos.ne']
          _ < (n : ℝ) := by linarith
      · rw [hdiv_eq, div_le_iff₀ hp_pos]
        calc (n : ℝ) ≤ 4 * X / (1 + topDelta X) := by linarith
          _ ≤ 4 * X := div_le_self (by linarith) (by linarith)
          _ = (4 * X / topR X v) * topR X v := by field_simp [hRv_pos.ne']
          _ ≤ (4 * X / topR X v) * (p : ℝ) :=
              mul_le_mul_of_nonneg_left hRv_lt.le (by positivity)
    have hb_eq : topBDiff X f n =
        f n * (((if n ∈ I_dyad ∧ Pretentious.hasPrimeFactorInRange (topP X) (topQ X) n
          then (1 : ℝ) else 0) - topWMain X n : ℝ) : ℂ) := by
      unfold topBDiff; congr 3
    rw [hb_eq]
    by_cases hcase1 : (n : ℝ) ≤ X - topQ X
    · have hnotI : n ∉ I_dyad := fun h ↦ by
        have hgt : X < (n : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp h).1
        linarith
      have hw0 : topWMain X n = 0 := by
        rw [hw_eq n]
        exact Finset.sum_eq_zero fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨hpP, hpn, hwin⟩
          exfalso; linarith [(hwin_bounds p hpP hpn hwin).1]
      simp [hnotI, hw0]
    · push Not at hcase1
      by_cases hcase2 : 4 * (1 + topDelta X) * X < (n : ℝ)
      · have hnotI : n ∉ I_dyad := fun h ↦ by
          have hle : (n : ℝ) ≤ 4 * X :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp h).2).trans (Nat.floor_le (by linarith))
          nlinarith
        have hw0 : topWMain X n = 0 := by
          rw [hw_eq n]
          exact Finset.sum_eq_zero fun p hp ↦ by
            rcases Finset.mem_filter.mp hp with ⟨hpP, hpn, hwin⟩
            exfalso; linarith [(hwin_bounds p hpP hpn hwin).2]
        simp [hnotI, hw0]
      · push Not at hcase2
        have hgt_lo : (1 + topDelta X) * X + 2 * topQ X < (n : ℝ) := by
          by_contra hle; push Not at hle
          apply hnot_lo
          exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hcase1,
            (Nat.le_floor_iff (by positivity)).mpr hle⟩
        have hle_hi : (n : ℝ) ≤ 4 * X / (1 + topDelta X) - 2 * topQ X := by
          by_contra hgt; push Not at hgt
          apply hnot_hi
          have hnonneg : 0 ≤ 4 * X / (1 + topDelta X) - 2 * topQ X := by
            have h1 : 4 * X / (1 + topDelta X) ≥ 2 * X := by
              rw [ge_iff_le, le_div_iff₀ (by linarith)]; nlinarith
            linarith
          exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hnonneg).mpr hgt,
            (Nat.le_floor_iff (by positivity)).mpr hcase2⟩
        have hn_dyad : n ∈ I_dyad := by
          refine Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr (by nlinarith),
            (Nat.le_floor_iff (by linarith)).mpr ?_⟩
          have hdiv : 4 * X / (1 + topDelta X) ≤ 4 * X :=
            div_le_self (by linarith) (by linarith)
          linarith
        by_cases hhas : Pretentious.hasPrimeFactorInRange (topP X) (topQ X) n
        · have hfilt_eq : Pset.filter (fun p ↦ p ∣ n ∧ topInWin X p (n / p)) =
              Pset.filter (· ∣ n) := by
            ext p; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hp, hpn, _⟩ ↦ ⟨hp, hpn⟩,
              fun ⟨hp, hpn⟩ ↦ ⟨hp, hpn, hinterior hgt_lo hle_hi p hp hpn⟩⟩
          have hω_pos : 0 < topOmega X n := by
            rcases (Pretentious.hasPrimeFactorInRange_iff (topP X) (topQ X) n).mp hhas with
              ⟨p, hp, hpn⟩
            exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpn⟩⟩
          have hw1 : topWMain X n = 1 := by
            rw [hw_eq n, hfilt_eq]
            have hcongr : ∑ p ∈ Pset.filter (· ∣ n),
                (1 : ℝ) / ((topOmega X (n / p) + 1 : ℕ) : ℝ) =
                ∑ _p ∈ Pset.filter (· ∣ n), (1 : ℝ) / (topOmega X n : ℝ) := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              rcases Finset.mem_filter.mp hp with ⟨hpP, hpn⟩
              have hnsq : ¬ p ^ 2 ∣ n := fun hsq ↦ hnot_sq ⟨p, hpP, hsq⟩
              rw [topOmega, topOmega,
                ← card_divisors_filter_eq_succ_of_not_sq hPset_pr hpP hpn hnsq]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
            exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hω_pos.ne')
          simp only [hn_dyad, hhas, and_self, ↓reduceIte, hw1, sub_self,
            Complex.ofReal_zero, mul_zero]
        · have hw0 : topWMain X n = 0 := by
            rw [hw_eq n]
            exact Finset.sum_eq_zero fun p hp ↦ by
              rcases Finset.mem_filter.mp hp with ⟨hpP, hpn, _⟩
              exact absurd
                ((Pretentious.hasPrimeFactorInRange_iff (topP X) (topQ X) n).mpr ⟨p, hpP, hpn⟩)
                hhas
          simp only [hn_dyad, hhas, and_false, ↓reduceIte, hw0, sub_self,
            Complex.ofReal_zero, mul_zero]
  have hsum_diff : ∑ n ∈ I_big, ‖topBDiff X f n‖ ^ 2 ≤ (B_bad.card : ℝ) := by
    have hterm : ∀ n ∈ I_big, ‖topBDiff X f n‖ ^ 2 ≤ if n ∈ B_bad then 1 else 0 := fun n hnI ↦ by
      by_cases hmem : n ∈ B_bad
      · simp only [hmem, ↓reduceIte]
        have hb_eq : topBDiff X f n =
            f n * (((if n ∈ I_dyad ∧ Pretentious.hasPrimeFactorInRange (topP X) (topQ X) n
              then (1 : ℝ) else 0) - topWMain X n : ℝ) : ℂ) := by
          unfold topBDiff; congr 3
        rw [hb_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        set c_n : ℝ := (if n ∈ I_dyad ∧ Pretentious.hasPrimeFactorInRange (topP X) (topQ X) n
          then (1 : ℝ) else 0) - topWMain X n
        have h1 : |c_n| ≤ 1 := by
          rcases hw_bd n with ⟨hw0, hw1⟩
          dsimp only [c_n]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
        have hmul : ‖f n‖ * |c_n| ≤ 1 := by
          calc ‖f n‖ * |c_n| ≤ 1 * 1 :=
                mul_le_mul (hf n) h1 (abs_nonneg _) zero_le_one
            _ = 1 := mul_one 1
        calc (‖f n‖ * |c_n|) ^ 2 ≤ 1 ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hmul 2
          _ = 1 := one_pow 2
      · simp only [hmem, ↓reduceIte, hb_zero_outside n hnI hmem, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, le_refl]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (fun n hn ↦ (Finset.mem_filter.mp hn).2)
  have hcard_sq : (B_sq.card : ℝ) ≤ 16 * X / topP X := by
    have hsq := card_sq_divisible_Ioc_le hPset_pr (by linarith : (2 : ℝ) ≤ topP X)
      (fun p hp ↦ (Pretentious.mem_primesInRange.mp hp).2.1) ⌊X / 2⌋₊ ⌊8 * X⌋₊
    have h8X : (⌊8 * X⌋₊ : ℝ) ≤ 8 * X := Nat.floor_le (by linarith)
    calc (B_sq.card : ℝ) ≤ (⌊8 * X⌋₊ : ℝ) * (2 / topP X) := hsq
      _ ≤ (8 * X) * (2 / topP X) := mul_le_mul_of_nonneg_right h8X (by positivity)
      _ = 16 * X / topP X := by ring
  have hcard_lo : (B_lo.card : ℝ) ≤ topDelta X * X + 3 * topQ X + 1 := by
    rw [Nat.card_Ioc]
    have hfl_hi : (⌊(1 + topDelta X) * X + 2 * topQ X⌋₊ : ℝ) ≤
        (1 + topDelta X) * X + 2 * topQ X := Nat.floor_le (by positivity)
    have hfl_lo : X - topQ X - 1 ≤ (⌊X - topQ X⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (X - topQ X)]
    by_cases hle : ⌊X - topQ X⌋₊ ≤ ⌊(1 + topDelta X) * X + 2 * topQ X⌋₊
    · rw [Nat.cast_sub hle]; linarith
    · have : ⌊(1 + topDelta X) * X + 2 * topQ X⌋₊ - ⌊X - topQ X⌋₊ = 0 := by omega
      rw [this, Nat.cast_zero]; nlinarith
  have hcard_hi : (B_hi.card : ℝ) ≤ 10 * topDelta X * X + 2 * topQ X + 1 := by
    rw [Nat.card_Ioc]
    have hdiv_ge : 4 * X * (1 - topDelta X) ≤ 4 * X / (1 + topDelta X) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (topDelta X)]
    have hfl_hi : (⌊4 * (1 + topDelta X) * X⌋₊ : ℝ) ≤ 4 * (1 + topDelta X) * X :=
      Nat.floor_le (by positivity)
    have hfl_lo : 4 * X / (1 + topDelta X) - 2 * topQ X - 1 ≤
        (⌊4 * X / (1 + topDelta X) - 2 * topQ X⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (4 * X / (1 + topDelta X) - 2 * topQ X)]
    by_cases hle : ⌊4 * X / (1 + topDelta X) - 2 * topQ X⌋₊ ≤ ⌊4 * (1 + topDelta X) * X⌋₊
    · rw [Nat.cast_sub hle]; nlinarith [mul_pos hδ_pos hX_pos]
    · have : ⌊4 * (1 + topDelta X) * X⌋₊ - ⌊4 * X / (1 + topDelta X) - 2 * topQ X⌋₊ = 0 := by
        omega
      rw [this, Nat.cast_zero]; nlinarith
  have hcard_bad : (B_bad.card : ℝ) ≤
      16 * X / topP X + 12 * topDelta X * X + 10 * topQ X + 4 := by
    have hu : (B_bad.card : ℝ) ≤ (B_sq.card : ℝ) + (B_lo.card : ℝ) + (B_hi.card : ℝ) := by
      have h1 : B_bad.card ≤ (B_sq ∪ B_lo).card + B_hi.card := Finset.card_union_le _ _
      have h2 : (B_sq ∪ B_lo).card ≤ B_sq.card + B_lo.card := Finset.card_union_le _ _
      exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
    nlinarith
  exact hsum_diff.trans hcard_bad

private lemma top_T2_main_v_le {C₁ X : ℝ} (hC₁ : 0 < C₁) (hX1000 : 1000 ≤ X)
    (hPQ : topP X < topQ X) (hlog10 : 10 ≤ Real.log X) (hQ_small : topQ X ≤ X / 100)
    (hX34_Q : X ^ (3 / 4 : ℝ) ≤ X / (2 * topQ X))
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {𝒯₂ : Finset ℝ}
    (hHM : ∀ {M : ℕ}, 1 ≤ M → X ^ (3 / 4 : ℝ) ≤ (M : ℝ) → ∀ b : ℕ → ℂ,
      ∑ t ∈ 𝒯₂, ‖∑ n ∈ Finset.Ioc M (4 * M), b n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ ^ 2 ≤
        (C₁ / (M : ℝ)) * ∑ n ∈ Finset.Ioc M (4 * M), ‖b n‖ ^ 2)
    {v : ℕ} (hv : v ∈ Finset.range (topV X)) :
    ∑ t ∈ 𝒯₂, ‖topMv X f v t‖ ^ 2 ≤ 8 * C₁ := by
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := by linarith
  have hδ_pos : 0 < topDelta X := by unfold topDelta; positivity
  have hRv_le_Q : topR X v ≤ topQ X := by
    have hv_lt : (v : ℝ) < Real.log (topQ X / topP X) / Real.log (1 + topDelta X) :=
      (Nat.lt_ceil).mp (Finset.mem_range.mp hv)
    have h1d_gt1 : 1 < 1 + topDelta X := by linarith
    have hP_pos : 0 < topP X := by unfold topP; exact Real.exp_pos _
    have h2 : (v : ℝ) * Real.log (1 + topDelta X) < Real.log (topQ X / topP X) :=
      (lt_div_iff₀ (Real.log_pos h1d_gt1)).mp hv_lt
    rw [← Real.log_pow] at h2
    have h3 : (1 + topDelta X) ^ v < topQ X / topP X := by
      have hexp := Real.exp_lt_exp.mpr h2
      rwa [Real.exp_log (pow_pos (by linarith) _),
        Real.exp_log (div_pos (hP_pos.trans hPQ) hP_pos)] at hexp
    unfold topR; rw [mul_comm]
    exact ((lt_div_iff₀ hP_pos).mp h3).le
  have hRv_pos : 0 < topR X v := by
    unfold topR; exact mul_pos (by unfold topP; exact Real.exp_pos _) (pow_pos (by linarith) _)
  set M : ℕ := ⌊X / topR X v⌋₊
  have hXR_ge100 : 100 ≤ X / topR X v := by rw [le_div_iff₀ hRv_pos]; linarith
  have hfl_M : X / topR X v < (M : ℝ) + 1 := Nat.lt_floor_add_one (X / topR X v)
  have hM_ge_half : X / (2 * topR X v) ≤ (M : ℝ) := by
    rw [show X / (2 * topR X v) = (X / topR X v) / 2 by ring]; linarith
  have hM_pos : 1 ≤ M := Nat.le_floor (by norm_num; linarith)
  have hX34_M : X ^ (3 / 4 : ℝ) ≤ (M : ℝ) := by
    calc X ^ (3 / 4 : ℝ) ≤ X / (2 * topQ X) := hX34_Q
      _ ≤ X / (2 * topR X v) :=
          div_le_div_of_nonneg_left hX_pos.le (by positivity) (by linarith)
      _ ≤ (M : ℝ) := hM_ge_half
  set M' : ℕ := 4 * M
  have hM'_pos : 1 ≤ M' := by omega
  have hX34_M' : X ^ (3 / 4 : ℝ) ≤ (M' : ℝ) :=
    hX34_M.trans (by exact_mod_cast (by omega : M ≤ M'))
  have h4XR_le : ⌊4 * X / topR X v⌋₊ ≤ 4 * M' := by
    have h1 : 4 * X / topR X v ≤ ((4 * M' : ℕ) : ℝ) := by
      have h16 : ((4 * M' : ℕ) : ℝ) = 16 * (M : ℝ) := by
        have : 4 * M' = 16 * M := by omega
        rw [this, Nat.cast_mul]; norm_num
      rw [h16, show 4 * X / topR X v = 4 * (X / topR X v) by ring]
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      linarith
    have h2 := Nat.floor_mono h1
    simpa only [Nat.floor_natCast] using h2
  set a_v : ℕ → ℂ := fun m ↦
    if m ≤ ⌊4 * X / topR X v⌋₊ then f m / ((topOmega X m + 1 : ℕ) : ℂ) else 0
  have ha_bd : ∀ m, ‖a_v m‖ ≤ 1 := fun m ↦ by
    dsimp only [a_v]
    split_ifs
    · rw [norm_div, Complex.norm_natCast]
      exact div_le_one_of_le₀
        ((hf m).trans (by exact_mod_cast (by omega : 1 ≤ topOmega X m + 1))) (Nat.cast_nonneg _)
    · simp
  have hsub_u : Finset.Ioc M ⌊4 * X / topR X v⌋₊ ⊆ Finset.Ioc M M' ∪ Finset.Ioc M' (4 * M') :=
    fun m hm ↦ by
      rw [Finset.mem_Ioc] at hm; rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioc]; omega
  have hdisj_u : Disjoint (Finset.Ioc M M') (Finset.Ioc M' (4 * M')) :=
    Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  have hMv_split : ∀ t ∈ 𝒯₂,
      ‖topMv X f v t‖ ^ 2 ≤
      2 * ‖∑ m ∈ Finset.Ioc M (4 * M),
          a_v m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ ^ 2 +
      2 * ‖∑ m ∈ Finset.Ioc M' (4 * M'),
          a_v m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ ^ 2 := fun t _ ↦ by
    have heq : topMv X f v t =
        (∑ m ∈ Finset.Ioc M M', a_v m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) +
        (∑ m ∈ Finset.Ioc M' (4 * M'), a_v m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
      unfold topMv
      rw [← Finset.sum_union hdisj_u, ← Finset.sum_subset hsub_u]
      · exact Finset.sum_congr rfl fun m hm ↦ by
          dsimp only [a_v]; simp only [(Finset.mem_Ioc.mp hm).2, ↓reduceIte]
      · intro m hm hnot
        have hgt : ⌊4 * X / topR X v⌋₊ < m := by
          simp only [Finset.mem_union, Finset.mem_Ioc] at hm hnot; omega
        dsimp only [a_v]; simp only [not_le.mpr hgt, ↓reduceIte, zero_mul]
    rw [heq]
    set x := ∑ m ∈ Finset.Ioc M M', a_v m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))
    set y := ∑ m ∈ Finset.Ioc M' (4 * M'), a_v m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
      (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)])
  have hhm_1 := hHM hM_pos hX34_M a_v
  have hhm_2 := hHM hM'_pos hX34_M' a_v
  have hsum1 : ∑ m ∈ Finset.Ioc M (4 * M), ‖a_v m‖ ^ 2 ≤ 3 * (M : ℝ) := by
    refine (Finset.sum_le_sum fun m _ ↦ show ‖a_v m‖ ^ 2 ≤ 1 by
      nlinarith [ha_bd m, norm_nonneg (a_v m)]).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
    have : 4 * M - M = 3 * M := by omega
    rw [this, Nat.cast_mul]; norm_num
  have hsum2 : ∑ m ∈ Finset.Ioc M' (4 * M'), ‖a_v m‖ ^ 2 ≤ 4 := by
    have hfilt : ∀ m ∈ Finset.Ioc M' (4 * M'),
        ‖a_v m‖ ^ 2 ≤ if m ∈ Finset.Ioc M' (M' + 4) then 1 else 0 := fun m hm_mem ↦ by
      by_cases hle : m ≤ ⌊4 * X / topR X v⌋₊
      · have hlt : m ≤ M' + 4 := by
          have hfl : (⌊4 * X / topR X v⌋₊ : ℝ) < (M' : ℝ) + 4 := by
            have hM'4 : (M' : ℝ) = 4 * (M : ℝ) := by exact_mod_cast rfl
            have hle4 : (⌊4 * X / topR X v⌋₊ : ℝ) ≤ 4 * (X / topR X v) := by
              rw [← show 4 * X / topR X v = 4 * (X / topR X v) by ring]
              exact Nat.floor_le (by positivity)
            linarith
          have : ⌊4 * X / topR X v⌋₊ < M' + 4 := by exact_mod_cast hfl
          omega
        have hmem : m ∈ Finset.Ioc M' (M' + 4) :=
          Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hm_mem).1, hlt⟩
        simp only [hmem, ↓reduceIte]; nlinarith [ha_bd m, norm_nonneg (a_v m)]
      · dsimp only [a_v]; simp only [hle, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]; split_ifs <;> norm_num
    refine (Finset.sum_le_sum hfilt).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : ((Finset.Ioc M' (4 * M')).filter (· ∈ Finset.Ioc M' (M' + 4))).card ≤ 4 := by
      calc _ ≤ (Finset.Ioc M' (M' + 4)).card :=
            Finset.card_le_card (fun m hm ↦ (Finset.mem_filter.mp hm).2)
        _ = M' + 4 - M' := Nat.card_Ioc M' (M' + 4)
        _ = 4 := by omega
    exact_mod_cast hc
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM'_ge4 : (4 : ℝ) ≤ (M' : ℝ) := by
    have : (M' : ℝ) = 4 * (M : ℝ) := by exact_mod_cast rfl
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    linarith
  have hbd_1 : (C₁ / (M : ℝ)) * ∑ m ∈ Finset.Ioc M (4 * M), ‖a_v m‖ ^ 2 ≤ 3 * C₁ := by
    calc _ ≤ (C₁ / (M : ℝ)) * (3 * (M : ℝ)) := mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = 3 * C₁ := by field_simp [hM_posR.ne']
  have hbd_2 : (C₁ / (M' : ℝ)) * ∑ m ∈ Finset.Ioc M' (4 * M'), ‖a_v m‖ ^ 2 ≤ C₁ := by
    calc _ ≤ (C₁ / (M' : ℝ)) * 4 := mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ ≤ (C₁ / 4) * 4 := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hC₁.le (by norm_num) hM'_ge4) (by norm_num)
      _ = C₁ := by ring
  refine (Finset.sum_le_sum hMv_split).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith [hhm_1.trans hbd_1, hhm_2.trans hbd_2]

private lemma top_T2_decomp {X : ℝ} (hX1000 : 1000 ≤ X) (hPQ : topP X < topQ X)
    (hlog10 : 10 ≤ Real.log X)
    {f : ArithmeticFunction ℂ} (hf_cm : f.IsCompletelyMultiplicative) (t : ℝ) :
    Pretentious.dyadicDirichletPoly f X t =
      (∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊,
        topBFree X f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) +
      (∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊,
        topBDiff X f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) +
      (∑ v ∈ Finset.range (topV X),
        Pretentious.primeDirichletPoly (topPset X v) f t * topMv X f v t) := by
  classical
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := by linarith
  have hδ_pos : 0 < topDelta X := by unfold topDelta; positivity
  have hδ_le : topDelta X ≤ 1 / 10 := by
    unfold topDelta; rw [div_le_div_iff₀ hlog_pos (by norm_num)]; linarith
  set I_big : Finset ℕ := Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊
  set I_dyad : Finset ℕ := Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊
  set Pset := Pretentious.primesInRange (topP X) (topQ X)
  have hIdyad_sub : I_dyad ⊆ I_big := fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn ⊢
    exact ⟨(Nat.floor_mono (by linarith)).trans_lt hn.1,
      hn.2.trans (Nat.floor_mono (by linarith))⟩
  have hD_main_eq : (∑ v ∈ Finset.range (topV X),
        Pretentious.primeDirichletPoly (topPset X v) f t * topMv X f v t) =
      ∑ n ∈ I_big,
        (f n * (topWMain X n : ℂ)) * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by
    have hexpand : (∑ v ∈ Finset.range (topV X),
          Pretentious.primeDirichletPoly (topPset X v) f t * topMv X f v t) =
        ∑ v ∈ Finset.range (topV X), ∑ p ∈ topPset X v,
          ∑ m ∈ Finset.Ioc ⌊X / topR X v⌋₊ ⌊4 * X / topR X v⌋₊,
            (f (p * m) / ((topOmega X m + 1 : ℕ) : ℂ)) *
              ((p * m : ℕ) : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Pretentious.primeDirichletPoly_def, topMv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hp_pos : (0 : ℝ) < p := by
        exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.pos
      have hm_pos : (0 : ℝ) < m := by
        have := (Finset.mem_Ioc.mp hm).1; exact_mod_cast (by omega : 0 < m)
      have hcpow_pm : ((p * m : ℕ) : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
          (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) *
            (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by
        rw [Nat.cast_mul, ← Complex.ofReal_natCast p, ← Complex.ofReal_natCast m,
          Complex.mul_cpow_ofReal_nonneg hp_pos.le hm_pos.le]
      rw [hf_cm.map_mul, hcpow_pm]; ring
    rw [hexpand]
    have hpm_mem : ∀ v ∈ Finset.range (topV X), ∀ p ∈ topPset X v,
        ∀ m ∈ Finset.Ioc ⌊X / topR X v⌋₊ ⌊4 * X / topR X v⌋₊, p * m ∈ I_big := by
      intro v _ p hp m hm
      rcases Pretentious.mem_primesInRange.mp hp with ⟨_, hRv_lt, hp_le⟩
      have hp_le_R : (p : ℝ) ≤ (1 + topDelta X) * topR X v := hp_le.trans (min_le_left _ _)
      have hRv_pos : 0 < topR X v := by
        unfold topR
        exact mul_pos (by unfold topP; exact Real.exp_pos _) (pow_pos (by linarith) _)
      have hm_gt : X / topR X v < (m : ℝ) :=
        (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hm).1
      have hm_le : (m : ℝ) ≤ 4 * X / topR X v :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by positivity))
      have hpm_gt : X / 2 < ((p * m : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        have h1 : X < (p : ℝ) * (m : ℝ) := by
          calc X = topR X v * (X / topR X v) := by field_simp [hRv_pos.ne']
            _ < (p : ℝ) * (m : ℝ) := mul_lt_mul'' hRv_lt hm_gt hRv_pos.le (by positivity)
        linarith
      have hpm_le : ((p * m : ℕ) : ℝ) ≤ 8 * X := by
        rw [Nat.cast_mul]
        calc (p : ℝ) * (m : ℝ) ≤ ((1 + topDelta X) * topR X v) * (4 * X / topR X v) :=
              mul_le_mul hp_le_R hm_le (by positivity) (by positivity)
          _ = 4 * (1 + topDelta X) * X := by field_simp [hRv_pos.ne']
          _ ≤ 8 * X := by nlinarith
      exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hpm_gt,
        (Nat.le_floor_iff (by linarith)).mpr hpm_le⟩
    have hdisj := topPset_disjoint_range (by linarith : 10 ≤ X)
    have hunion := topPset_biUnion_eq (by linarith : 10 ≤ X) hPQ
    have hrhs_expand : ∑ n ∈ I_big,
        (f n * (topWMain X n : ℂ)) * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
        ∑ n ∈ I_big, ∑ p ∈ Pset.filter (fun p ↦ p ∣ n ∧ topInWin X p (n / p)),
          (f n / ((topOmega X (n / p) + 1 : ℕ) : ℂ)) *
            (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hw : topWMain X n = ∑ p ∈ Pset.filter (fun p ↦ p ∣ n ∧ topInWin X p (n / p)),
          (1 : ℝ) / ((topOmega X (n / p) + 1 : ℕ) : ℝ) := by unfold topWMain; congr 1
      rw [hw]; push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
    rw [hrhs_expand]
    have hrhs_swap : ∑ n ∈ I_big, ∑ p ∈ Pset.filter (fun p ↦ p ∣ n ∧ topInWin X p (n / p)),
        (f n / ((topOmega X (n / p) + 1 : ℕ) : ℂ)) * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
        ∑ p ∈ Pset, ∑ n ∈ I_big.filter (fun n ↦ p ∣ n ∧ topInWin X p (n / p)),
          (f n / ((topOmega X (n / p) + 1 : ℕ) : ℂ)) *
            (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hrhs_swap]
    have hPset_eq : Pset = (Finset.range (topV X)).biUnion (topPset X) := hunion.symm
    rw [hPset_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    have hv_uniq : ∀ w ∈ Finset.range (topV X), p ∈ topPset X w → w = v := fun w hw hpw ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hw hv hne) hpw hp
    have hp_pos : 0 < p := (Pretentious.mem_primesInRange.mp hp).1.pos
    refine Finset.sum_bij (fun m _ ↦ p * m) ?_ ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_filter.mpr ⟨hpm_mem v hv p hp m hm, dvd_mul_right p m,
        v, hv, hp, by rwa [Nat.mul_div_cancel_left m hp_pos]⟩
    · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hp_pos h
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨_, hpn, w, hw, hpw, hm⟩
      have hwv : w = v := hv_uniq w hw hpw
      subst hwv
      exact ⟨n / p, hm, Nat.mul_div_cancel' hpn⟩
    · intro m _; rw [Nat.mul_div_cancel_left m hp_pos]
  rw [hD_main_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hcoeff : ∀ n ∈ I_big,
      (topBFree X f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) +
        topBDiff X f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) +
        f n * (topWMain X n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
      (if n ∈ I_dyad then f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) else 0) := by
    intro n _
    have hbf : topBFree X f n =
        if n ∈ I_dyad ∧ ¬ Pretentious.hasPrimeFactorInRange (topP X) (topQ X) n
        then f n else 0 := by unfold topBFree; congr 1
    have hbd : topBDiff X f n =
        f n * (((if n ∈ I_dyad ∧ Pretentious.hasPrimeFactorInRange (topP X) (topQ X) n
          then (1 : ℝ) else 0) - topWMain X n : ℝ) : ℂ) := by unfold topBDiff; congr 3
    rw [hbf, hbd]
    by_cases hI : n ∈ I_dyad
    · by_cases hP : Pretentious.hasPrimeFactorInRange (topP X) (topQ X) n
      · simp only [hI, hP, not_true_eq_false, and_false, and_self, ↓reduceIte, zero_mul,
          zero_add, Complex.ofReal_sub, Complex.ofReal_one]; ring
      · simp only [hI, hP, not_false_eq_true, and_self, and_false, ↓reduceIte,
          Complex.ofReal_sub, Complex.ofReal_zero]; ring
    · simp only [hI, false_and, ↓reduceIte, zero_mul, zero_add, Complex.ofReal_sub,
        Complex.ofReal_zero]; ring
  rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_filter,
    show I_big.filter (· ∈ I_dyad) = I_dyad from Finset.filter_mem_eq_inter.trans
      (Finset.inter_eq_right.mpr hIdyad_sub)]
  exact Pretentious.dyadicDirichletPoly_def f X t

/-- **`𝒯₂` bound**: On any 1-well-spaced `𝒯₂ ⊆ [-X, X]` with `𝒯₂.card ≤ X ^ (1 / 5)` on which
all geometric prime Dirichlet polynomials `P_v(t)` (`v < topV X`) satisfy
`‖P_v(t)‖ ≤ (log X)^{-10}`, the mean square of `dyadicDirichletPoly f X t` over `𝒯₂` is `≤ ε`. -/
theorem exists_sum_dyadicDirichletPoly_top_T2_le {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 10 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
          ∀ {𝒯₂ : Finset ℝ},
            (∀ t ∈ 𝒯₂, |t| ≤ X) →
            (∀ t₁ ∈ 𝒯₂, ∀ t₂ ∈ 𝒯₂, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
            (𝒯₂.card : ℝ) ≤ X ^ (1 / 5 : ℝ) →
            (∀ t ∈ 𝒯₂, ∀ v < topV X,
              ‖Pretentious.primeDirichletPoly (topPset X v) f t‖ ≤ (Real.log X) ^ (-10 : ℝ)) →
            ∑ t ∈ 𝒯₂, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤ ε := by
  obtain ⟨C₁, X₁, hC₁, hX₁, hHM1⟩ := exists_hm_Ioc_unit_le
  obtain ⟨C₂, X₂, hC₂, hX₂, hHM2⟩ := exists_hm_half_eight_le
  have hev : ∀ᶠ X : ℝ in atTop,
      max X₁ X₂ ≤ X ∧ 1000 ≤ X ∧ 4 ≤ topP X ∧ topP X < topQ X ∧
      (topV X : ℝ) ≤ 2 * (Real.log X) ^ 2 ∧
      10 ≤ Real.log X ∧
      topQ X ≤ X / 100 ∧
      3 * C₂ * (4 / ((1 / 40 : ℝ) * Real.log (Real.log X) - 10) +
        2 * (topQ X) ^ 2 / (X * ((1 / 40 : ℝ) * Real.log (Real.log X) - 10) ^ 2)) ≤ ε / 3 ∧
      3 * C₂ * (16 / topP X + 12 * topDelta X + 10 * topQ X / X + 4 / X) ≤ ε / 3 ∧
      3 * (8 * C₁ * (2 * (Real.log X) ^ 2) ^ 2 * ((Real.log X) ^ (-10 : ℝ)) ^ 2) ≤ ε / 3 ∧
      1 ≤ (1 / 40 : ℝ) * Real.log (Real.log X) - 10 ∧
      X ^ (3 / 4 : ℝ) ≤ X / (2 * topQ X) := by
    have hll : Tendsto (fun X : ℝ ↦ Real.log (Real.log X)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have hA_top : Tendsto (fun X : ℝ ↦ (1 / 40 : ℝ) * Real.log (Real.log X) - 10) atTop atTop :=
      (hll.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
    have hinvA : Tendsto (fun X : ℝ ↦ 1 / ((1 / 40 : ℝ) * Real.log (Real.log X) - 10))
        atTop (nhds 0) := tendsto_const_nhds.div_atTop hA_top
    have hQ2X : Tendsto (fun X : ℝ ↦ (topQ X) ^ 2 / X) atTop (nhds 0) := by
      have h := tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 5 by norm_num)
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      unfold topQ
      rw [← Real.rpow_natCast (X ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hX.le,
        show -(4 / 5 : ℝ) = (1 / 10 : ℝ) * (2 : ℕ) - 1 by norm_num,
        Real.rpow_sub hX, Real.rpow_one]
    have hQX : Tendsto (fun X : ℝ ↦ topQ X / X) atTop (nhds 0) := by
      have h := tendsto_rpow_neg_atTop (show (0 : ℝ) < 9 / 10 by norm_num)
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      unfold topQ
      rw [show -(9 / 10 : ℝ) = (1 / 10 : ℝ) - 1 by norm_num, Real.rpow_sub hX, Real.rpow_one]
    have hinvP : Tendsto (fun X : ℝ ↦ 1 / topP X) atTop (nhds 0) := by
      have h := Real.tendsto_exp_atTop.comp
        ((tendsto_rpow_atTop (show (0 : ℝ) < 39 / 40 by norm_num)).comp Real.tendsto_log_atTop)
      exact tendsto_const_nhds.div_atTop h
    have hinvLog : Tendsto (fun X : ℝ ↦ 1 / Real.log X) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hinvX : Tendsto (fun X : ℝ ↦ 1 / X) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlog16 : Tendsto (fun X : ℝ ↦ (Real.log X) ^ (-16 : ℝ)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 16 by norm_num)).comp Real.tendsto_log_atTop
    have hX15 : Tendsto (fun X : ℝ ↦ X ^ (3 / 20 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    filter_upwards [topP_le_topQ_eventually, eventually_ge_atTop (max (max X₁ X₂) 1000),
      Real.tendsto_log_atTop.eventually_ge_atTop (10 : ℝ),
      hA_top.eventually_ge_atTop (1 : ℝ),
      hinvA.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (72 * C₂) by positivity)),
      hQ2X.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (36 * C₂) by positivity)),
      hQX.eventually (Iio_mem_nhds (show (0 : ℝ) < min (1 / 100) (ε / (360 * C₂)) by positivity)),
      hinvP.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (576 * C₂) by positivity)),
      hinvLog.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (432 * C₂) by positivity)),
      hinvX.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (144 * C₂) by positivity)),
      hlog16.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (288 * C₁) by positivity)),
      hX15.eventually_ge_atTop (2 : ℝ)] with X htop hXmax hlog10 hA1 h1 h2 h3 h4 h5 h6 h7 h8
    rcases htop with ⟨_, hP4, hPQ, hV, _⟩
    have hX1000 : 1000 ≤ X := (le_max_right _ _).trans hXmax
    have hX12 : max X₁ X₂ ≤ X := (le_max_left _ _).trans hXmax
    have hX_pos : 0 < X := by linarith
    have hlog_pos : 0 < Real.log X := by linarith
    have hQ_pos : 0 < topQ X := by unfold topQ; positivity
    refine ⟨hX12, hX1000, hP4, hPQ, hV, hlog10, ?_, ?_, ?_, ?_, hA1, ?_⟩
    · have h3a : topQ X / X < 1 / 100 := lt_of_lt_of_le h3 (min_le_left _ _)
      exact (div_le_iff₀ hX_pos).mp h3a.le |> fun h ↦ by linarith
    · set A := (1 / 40 : ℝ) * Real.log (Real.log X) - 10
      have hA_pos : 0 < A := by linarith
      have hterm1 : 3 * C₂ * (4 / A) ≤ ε / 6 := by
        have hm := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 12 * C₂ by positivity)
        have e1 : 12 * C₂ * (1 / A) = 3 * C₂ * (4 / A) := by ring
        have e2 : 12 * C₂ * (ε / (72 * C₂)) = ε / 6 := by field_simp [hC₂.ne']; ring
        linarith
      have hterm2 : 3 * C₂ * (2 * (topQ X) ^ 2 / (X * A ^ 2)) ≤ ε / 6 := by
        have hA2 : (1 : ℝ) ≤ A ^ 2 := by nlinarith
        have hdiv : (topQ X) ^ 2 / (X * A ^ 2) ≤ (topQ X) ^ 2 / X := by
          rw [div_mul_eq_div_div]
          exact div_le_self (by positivity) hA2
        have hm := mul_le_mul_of_nonneg_left (hdiv.trans h2.le) (show 0 ≤ 6 * C₂ by positivity)
        have e1 : 6 * C₂ * ((topQ X) ^ 2 / (X * A ^ 2)) =
            3 * C₂ * (2 * (topQ X) ^ 2 / (X * A ^ 2)) := by ring
        have e2 : 6 * C₂ * (ε / (36 * C₂)) = ε / 6 := by field_simp [hC₂.ne']; ring
        linarith
      linarith
    · have h3b : topQ X / X ≤ ε / (360 * C₂) := (lt_of_lt_of_le h3 (min_le_right _ _)).le
      have ha : 3 * C₂ * (16 / topP X) ≤ ε / 12 := by
        have hm := mul_le_mul_of_nonneg_left h4.le (show 0 ≤ 48 * C₂ by positivity)
        have e1 : 48 * C₂ * (1 / topP X) = 3 * C₂ * (16 / topP X) := by ring
        have e2 : 48 * C₂ * (ε / (576 * C₂)) = ε / 12 := by field_simp [hC₂.ne']; ring
        linarith
      have hb : 3 * C₂ * (12 * topDelta X) ≤ ε / 12 := by
        have hm := mul_le_mul_of_nonneg_left h5.le (show 0 ≤ 36 * C₂ by positivity)
        have e1 : 36 * C₂ * (1 / Real.log X) = 3 * C₂ * (12 * topDelta X) := by
          unfold topDelta; ring
        have e2 : 36 * C₂ * (ε / (432 * C₂)) = ε / 12 := by field_simp [hC₂.ne']; ring
        linarith
      have hc : 3 * C₂ * (10 * topQ X / X) ≤ ε / 12 := by
        have hm := mul_le_mul_of_nonneg_left h3b (show 0 ≤ 30 * C₂ by positivity)
        have e1 : 30 * C₂ * (topQ X / X) = 3 * C₂ * (10 * topQ X / X) := by ring
        have e2 : 30 * C₂ * (ε / (360 * C₂)) = ε / 12 := by field_simp [hC₂.ne']; ring
        linarith
      have hd : 3 * C₂ * (4 / X) ≤ ε / 12 := by
        have hm := mul_le_mul_of_nonneg_left h6.le (show 0 ≤ 12 * C₂ by positivity)
        have e1 : 12 * C₂ * (1 / X) = 3 * C₂ * (4 / X) := by ring
        have e2 : 12 * C₂ * (ε / (144 * C₂)) = ε / 12 := by field_simp [hC₂.ne']; ring
        linarith
      linarith
    · have hpow_eq : (2 * (Real.log X) ^ 2) ^ 2 * ((Real.log X) ^ (-10 : ℝ)) ^ 2 =
          4 * (Real.log X) ^ (-16 : ℝ) := by
        rw [mul_pow, ← pow_mul, show (Real.log X) ^ (4 : ℕ) = (Real.log X) ^ (4 : ℝ) from
          (Real.rpow_natCast _ 4).symm, ← Real.rpow_natCast ((Real.log X) ^ (-10 : ℝ)) 2,
          ← Real.rpow_mul hlog_pos.le, mul_assoc, ← Real.rpow_add hlog_pos]
        norm_num
      rw [show 3 * (8 * C₁ * (2 * (Real.log X) ^ 2) ^ 2 * ((Real.log X) ^ (-10 : ℝ)) ^ 2) =
        3 * (8 * C₁ * ((2 * (Real.log X) ^ 2) ^ 2 * ((Real.log X) ^ (-10 : ℝ)) ^ 2)) by ring,
        hpow_eq]
      have hm := mul_le_mul_of_nonneg_left h7.le (show 0 ≤ 96 * C₁ by positivity)
      have e1 : 96 * C₁ * (Real.log X) ^ (-16 : ℝ) =
          3 * (8 * C₁ * (4 * (Real.log X) ^ (-16 : ℝ))) := by ring
      have e2 : 96 * C₁ * (ε / (288 * C₁)) = ε / 3 := by field_simp [hC₁.ne']; ring
      linarith
    · rw [le_div_iff₀ (by positivity)]
      unfold topQ
      calc X ^ (3 / 4 : ℝ) * (2 * X ^ (1 / 10 : ℝ))
          = 2 * (X ^ (3 / 4 : ℝ) * X ^ (1 / 10 : ℝ)) := by ring
        _ = 2 * X ^ (17 / 20 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ X ^ (3 / 20 : ℝ) * X ^ (17 / 20 : ℝ) := by gcongr
        _ = X := by rw [← Real.rpow_add hX_pos]; norm_num
  rcases eventually_atTop.mp hev with ⟨X₀', hX₀'⟩
  refine ⟨max X₀' 10, le_max_right _ _,
    fun {X} hX {f} hf_cm hf {𝒯₂} h𝒯_bd h𝒯_sep h𝒯_card hP_small ↦ ?_⟩
  rcases hX₀' X ((le_max_left X₀' 10).trans hX) with
    ⟨hX12, hX1000, hP4, hPQ, hV_le, hlog10, hQ_small, hbd1, hbd2, hbd3, hA1, hX34_Q⟩
  have hX_pos : 0 < X := by linarith
  set D_free : ℝ → ℂ := fun t ↦
    ∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊,
      topBFree X f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))
  set D_diff : ℝ → ℂ := fun t ↦
    ∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊,
      topBDiff X f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))
  set D_main : ℝ → ℂ := fun t ↦
    ∑ v ∈ Finset.range (topV X),
      Pretentious.primeDirichletPoly (topPset X v) f t * topMv X f v t
  have hsplit3 : ∑ t ∈ 𝒯₂, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤
      3 * (∑ t ∈ 𝒯₂, ‖D_free t‖ ^ 2) + 3 * (∑ t ∈ 𝒯₂, ‖D_diff t‖ ^ 2) +
      3 * (∑ t ∈ 𝒯₂, ‖D_main t‖ ^ 2) := by
    have hpt : ∀ t ∈ 𝒯₂, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤
        3 * ‖D_free t‖ ^ 2 + 3 * ‖D_diff t‖ ^ 2 + 3 * ‖D_main t‖ ^ 2 := fun t _ ↦ by
      rw [top_T2_decomp hX1000 hPQ hlog10 hf_cm t]
      have htri : ‖D_free t + D_diff t + D_main t‖ ≤ ‖D_free t‖ + ‖D_diff t‖ + ‖D_main t‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by
        nlinarith [sq_nonneg (‖D_free t‖ - ‖D_diff t‖), sq_nonneg (‖D_diff t‖ - ‖D_main t‖),
          sq_nonneg (‖D_main t‖ - ‖D_free t‖)])
    refine (Finset.sum_le_sum hpt).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpart1 : 3 * ∑ t ∈ 𝒯₂, ‖D_free t‖ ^ 2 ≤ ε / 3 := by
    have h1 := hHM2 ((le_max_right X₁ X₂).trans hX12) (topBFree X f) 𝒯₂ h𝒯_bd h𝒯_sep h𝒯_card
    have h2 := top_T2_free_l2_le hX1000 hP4 hPQ hlog10 hA1 hf
    set A₀ := (1 / 40 : ℝ) * Real.log (Real.log X) - 10
    calc 3 * ∑ t ∈ 𝒯₂, ‖D_free t‖ ^ 2
        ≤ 3 * ((C₂ / X) * ∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊, ‖topBFree X f n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 zero_le_three
      _ ≤ 3 * ((C₂ / X) * (4 * X / A₀ + 2 * (topQ X) ^ 2 / A₀ ^ 2)) := by gcongr
      _ = 3 * C₂ * (4 / A₀ + 2 * (topQ X) ^ 2 / (X * A₀ ^ 2)) := by
          field_simp [hX_pos.ne']
      _ ≤ ε / 3 := hbd1
  have hpart2 : 3 * ∑ t ∈ 𝒯₂, ‖D_diff t‖ ^ 2 ≤ ε / 3 := by
    have h1 := hHM2 ((le_max_right X₁ X₂).trans hX12) (topBDiff X f) 𝒯₂ h𝒯_bd h𝒯_sep h𝒯_card
    have h2 := top_T2_diff_l2_le hX1000 hP4 hPQ hlog10 hQ_small hf
    calc 3 * ∑ t ∈ 𝒯₂, ‖D_diff t‖ ^ 2
        ≤ 3 * ((C₂ / X) * ∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊, ‖topBDiff X f n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 zero_le_three
      _ ≤ 3 * ((C₂ / X) * (16 * X / topP X + 12 * topDelta X * X + 10 * topQ X + 4)) := by gcongr
      _ = 3 * C₂ * (16 / topP X + 12 * topDelta X + 10 * topQ X / X + 4 / X) := by
          field_simp [hX_pos.ne']
      _ ≤ ε / 3 := hbd2
  have hpart3 : 3 * ∑ t ∈ 𝒯₂, ‖D_main t‖ ^ 2 ≤ ε / 3 := by
    have hcs : ∀ t ∈ 𝒯₂, ‖D_main t‖ ^ 2 ≤
        (topV X : ℝ) * ((Real.log X) ^ (-10 : ℝ)) ^ 2 *
          ∑ v ∈ Finset.range (topV X), ‖topMv X f v t‖ ^ 2 := by
      intro t ht
      have htri : ‖D_main t‖ ≤ ∑ v ∈ Finset.range (topV X),
          ((Real.log X) ^ (-10 : ℝ)) * ‖topMv X f v t‖ := by
        dsimp only [D_main]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hP_small t ht v (Finset.mem_range.mp hv)) (norm_nonneg _)
      rw [← Finset.mul_sum] at htri
      have hsq1 : ‖D_main t‖ ^ 2 ≤
          ((Real.log X) ^ (-10 : ℝ)) ^ 2 *
            (∑ v ∈ Finset.range (topV X), ‖topMv X f v t‖) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs_v : (∑ v ∈ Finset.range (topV X), ‖topMv X f v t‖) ^ 2 ≤
          (topV X : ℝ) * ∑ v ∈ Finset.range (topV X), ‖topMv X f v t‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (topV X))
          (fun _ ↦ (1 : ℝ)) (fun v ↦ ‖topMv X f v t‖)
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one] using h
      calc ‖D_main t‖ ^ 2
          ≤ ((Real.log X) ^ (-10 : ℝ)) ^ 2 *
              ((topV X : ℝ) * ∑ v ∈ Finset.range (topV X), ‖topMv X f v t‖ ^ 2) :=
            hsq1.trans (mul_le_mul_of_nonneg_left hcs_v (sq_nonneg _))
        _ = (topV X : ℝ) * ((Real.log X) ^ (-10 : ℝ)) ^ 2 *
              ∑ v ∈ Finset.range (topV X), ‖topMv X f v t‖ ^ 2 := by ring
    have hsum_v : ∀ v ∈ Finset.range (topV X), ∑ t ∈ 𝒯₂, ‖topMv X f v t‖ ^ 2 ≤ 8 * C₁ :=
      fun v hv ↦
        top_T2_main_v_le hC₁ hX1000 hPQ hlog10 hQ_small hX34_Q hf
          (fun hM hM34 b ↦ hHM1 ((le_max_left X₁ X₂).trans hX12) hM hM34 b 𝒯₂
            h𝒯_bd h𝒯_sep h𝒯_card) hv
    calc 3 * ∑ t ∈ 𝒯₂, ‖D_main t‖ ^ 2
        ≤ 3 * ∑ t ∈ 𝒯₂, ((topV X : ℝ) * ((Real.log X) ^ (-10 : ℝ)) ^ 2 *
            ∑ v ∈ Finset.range (topV X), ‖topMv X f v t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcs) zero_le_three
      _ = 3 * ((topV X : ℝ) * ((Real.log X) ^ (-10 : ℝ)) ^ 2 *
            ∑ v ∈ Finset.range (topV X), ∑ t ∈ 𝒯₂, ‖topMv X f v t‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 3 * ((topV X : ℝ) * ((Real.log X) ^ (-10 : ℝ)) ^ 2 *
            ((topV X : ℝ) * (8 * C₁))) := by
          gcongr
          calc ∑ v ∈ Finset.range (topV X), ∑ t ∈ 𝒯₂, ‖topMv X f v t‖ ^ 2
              ≤ ∑ _v ∈ Finset.range (topV X), (8 * C₁) := Finset.sum_le_sum hsum_v
            _ = (topV X : ℝ) * (8 * C₁) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 3 * (8 * C₁ * (topV X : ℝ) ^ 2 * ((Real.log X) ^ (-10 : ℝ)) ^ 2) := by ring
      _ ≤ 3 * (8 * C₁ * (2 * (Real.log X) ^ 2) ^ 2 * ((Real.log X) ^ (-10 : ℝ)) ^ 2) := by
          gcongr
      _ ≤ ε / 3 := hbd3
  linarith

end PaperLib.Pretentious
