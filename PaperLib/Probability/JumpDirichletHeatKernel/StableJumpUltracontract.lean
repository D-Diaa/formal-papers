module

public import PaperLib.Probability.JumpDirichletHeatKernel.StableJumpBounds

import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Intrinsic Ultracontractivity for Symmetric Stable Processes ($0 < \alpha < 2$)

Survival-probability domination by the ground-state eigenfunction on arbitrary bounded open
domains $D \subset \mathbb{R}^d$ for isotropic $\alpha$-stable processes with $0 < \alpha < 2$:

* Punctured-domain survival bound on $U = D \setminus \overline{B}(x_0, r)$ from the discrete
  telescoping estimate in `StableJumpBounds`.
* Dyadic optional stopping across $B' = B(x_0, 2 r)$ via shifted Markov chains.
* Main bound `exists_survivalProb_le_mul_groundState_of_alpha_lt_two`.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory

section AlphaLtTwoUltracontract

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

/-! ### Survival Probability Bound on Punctured Domain $U = D \setminus B$ -/

private lemma survivalProb_add_eq_integral
    {V : Set (EuclideanSpace ℝ (Fin d))} {q : ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsSymmetricSubMarkovDensity V q volume) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    survivalProb q V (s + t) x volume = ∫ y in V, q s x y * survivalProb q V t y volume := by
  have hmeas_prod : Measurable (fun w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (q s x w.1 * q t w.1 w.2)) :=
    ((hq.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_fst))).mul
      (hq.measurable.comp (measurable_const.prodMk
        (measurable_fst.prodMk measurable_snd)))).ennreal_ofReal
  have hs_meas : Measurable (fun y ↦ survivalProb q V t y volume) :=
    (hq.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hrhs_int : IntegrableOn (fun y ↦ q s x y * survivalProb q V t y volume) V volume := by
    refine (hq.integrableOn hs x).mono'
      ((hq.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
        hs_meas).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hq.nonneg hs x y) (hq.survivalProb_nonneg ht y))]
    exact mul_le_of_le_one_right (hq.nonneg hs x y) (hq.survivalProb_le_one ht y)
  have heq : ENNReal.ofReal (survivalProb q V (s + t) x volume) =
      ENNReal.ofReal (∫ y in V, q s x y * survivalProb q V t y volume) := by
    rw [survivalProb_apply, ofReal_integral_eq_lintegral_ofReal (hq.integrableOn (add_pos hs ht) x)
      (ae_of_all _ fun z ↦ hq.nonneg (add_pos hs ht) x z)]
    have h1 : (∫⁻ z in V, ENNReal.ofReal (q (s + t) x z)) =
        ∫⁻ z in V, ∫⁻ y in V, ENNReal.ofReal (q s x y * q t y z) := by
      refine lintegral_congr fun z ↦ ?_
      rw [hq.chapmanKolmogorov hs ht x z,
        ofReal_integral_eq_lintegral_ofReal (hq.integrableOn_mul hs ht x z)
          (ae_of_all _ fun y ↦ mul_nonneg (hq.nonneg hs x y) (hq.nonneg ht y z))]
    rw [h1, ← lintegral_lintegral_swap hmeas_prod.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hrhs_int
        (ae_of_all _ fun y ↦ mul_nonneg (hq.nonneg hs x y) (hq.survivalProb_nonneg ht y))]
    refine lintegral_congr fun y ↦ ?_
    simp_rw [ENNReal.ofReal_mul (hq.nonneg hs x y)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      survivalProb_apply, ofReal_integral_eq_lintegral_ofReal (hq.integrableOn ht y)
        (ae_of_all _ fun z ↦ hq.nonneg ht y z)]
  exact (ENNReal.ofReal_eq_ofReal_iff (hq.survivalProb_nonneg (add_pos hs ht) x)
    (integral_nonneg fun y ↦ mul_nonneg (hq.nonneg hs x y) (hq.survivalProb_nonneg ht y))).mp heq

private lemma survivalProb_punctured_le_groundState
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (hα : α < 2) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball3 : closedBall x₀ (3 * r) ⊆ D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig m_B : ℝ}
    (heig_pos : 0 < eig) (hmB_pos : 0 < m_B)
    (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ M > 0, ∀ x ∈ D, φ x ≤ M)
    (hφ_lb : ∀ y ∈ closedBall x₀ r, m_B ≤ φ y)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D, ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x)
    {c_jump : ℝ} (hcj_pos : 0 < c_jump)
    (hcj : ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ z ∈ D, ∀ y ∈ D, c_jump * h ≤ p h z y) :
    let c_B : ℝ := c_jump * volume.real (closedBall x₀ r) / 2
    0 < c_B ∧ ∀ {s : ℝ}, 0 < s → ∀ x ∈ D \ closedBall x₀ r,
      survivalProb (pD (D \ closedBall x₀ r)) (D \ closedBall x₀ r) s x volume ≤
        (2 / (m_B * c_B * s)) * φ x := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := closedBall x₀ r
  let U : Set (EuclideanSpace ℝ (Fin d)) := D \ B
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hB_sub_D : B ⊆ D := (closedBall_subset_closedBall (by linarith)).trans hball3
  have hU_open : IsOpen U := hD_open.sdiff isClosed_closedBall
  have hvolB_pos : 0 < volume.real B := by
    have hball_pos : 0 < volume (ball x₀ r) := Metric.measure_ball_pos volume x₀ hr
    exact ENNReal.toReal_pos (lt_of_lt_of_le hball_pos (measure_mono ball_subset_closedBall)).ne'
      measure_closedBall_lt_top.ne
  let c_B : ℝ := c_jump * volume.real B / 2
  have hcB_pos : 0 < c_B := by positivity
  refine ⟨hcB_pos, fun {s} hs x hxU ↦ ?_⟩
  have hV_bound : ∀ {V : Set (EuclideanSpace ℝ (Fin d))}, IsOpen V → closure V ⊆ U →
      ∀ z ∈ V, survivalProb (pD V) V s z volume ≤ (2 / (m_B * c_B * s)) * φ z := by
    intro V hV_open hV_cl z hzV
    obtain ⟨h₀, hh₀_pos, hh₀_lb⟩ :=
      exists_killed_ball_jump_lower hsys hα hD_open hD_bdd hr hball3 hV_open hV_cl hcj_pos hcj
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (s / h₀)
    let N : ℕ := max N₀ 2
    have hN_ge2 : 2 ≤ N := le_max_right _ _
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let h : ℝ := s / (N : ℝ)
    have hh_pos : 0 < h := div_pos hs hN_pos
    have hh_le : h ≤ h₀ := by
      dsimp only [h]
      rw [div_le_iff₀ hN_pos]
      have h1 : s / h₀ < (N : ℝ) := hN₀.trans_le (by exact_mod_cast le_max_left N₀ 2)
      rw [div_lt_iff₀ hh₀_pos] at h1
      linarith
    have hV_sub_U : V ⊆ U := subset_closure.trans hV_cl
    have hV_sub_D : V ⊆ D := hV_sub_U.trans sdiff_subset
    have hkD := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
    have hkV := hsys.killedFamily.isSymmetricSubMarkovDensity hV_open
    let gB : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∫ y in B, pD D h u y
    have hgB_meas : Measurable gB :=
      (hkD.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
        |>.integral_prod_right'.measurable
    have hgB_nn : ∀ u, 0 ≤ gB u := fun u ↦ integral_nonneg fun y ↦ hkD.nonneg hh_pos u y
    have hgB_le1 : ∀ u ∈ D, gB u ≤ 1 := fun u _ ↦
      (setIntegral_mono_set (hkD.integrableOn hh_pos u)
        (ae_of_all _ fun y ↦ hkD.nonneg hh_pos u y) hB_sub_D.eventuallySubset).trans
        (by simpa [survivalProb_apply] using hkD.survivalProb_le_one hh_pos u)
    have hstep_k : ∀ k : ℕ, ∀ w ∈ V,
        c_B * h * survivalProb (pD V) V (((k + 1 : ℕ) : ℝ) * h) w volume ≤
          iterOp (pD D) U h (k + 1) gB w := by
      intro k
      induction k with
      | zero =>
          intro w _
          simp only [zero_add, Nat.cast_one, one_mul]
          change c_B * h * survivalProb (pD V) V h w volume ≤ ∫ y in U, pD D h w y * gB y
          have hint_D := iterOp_integrableOn hkD hU_open.measurableSet sdiff_subset hh_pos 0
            hgB_meas hgB_nn zero_le_one hgB_le1 w
          calc c_B * h * survivalProb (pD V) V h w volume
              = ∫ y in V, pD V h w y * (c_B * h) := by
                rw [integral_mul_const, ← survivalProb_apply, mul_comm]
            _ ≤ ∫ y in V, pD D h w y * gB y :=
                setIntegral_mono_on ((hkV.integrableOn hh_pos w).mul_const _)
                  (hint_D.mono_set hV_sub_U) hV_open.measurableSet fun y hy ↦
                  mul_le_mul (hsys.killedFamily.le_of_subset hV_open hD_open hV_sub_D hh_pos w y)
                    (hh₀_lb hh_pos hh_le y hy) (by positivity) (hkD.nonneg hh_pos w y)
            _ ≤ ∫ y in U, pD D h w y * gB y :=
                setIntegral_mono_set hint_D
                  (ae_of_all _ fun y ↦ mul_nonneg (hkD.nonneg hh_pos w y) (hgB_nn y))
                  hV_sub_U.eventuallySubset
      | succ k ih =>
          intro w _
          have ht_pos : 0 < ((k + 1 : ℕ) : ℝ) * h := by positivity
          have hadd : ((k + 2 : ℕ) : ℝ) * h = h + ((k + 1 : ℕ) : ℝ) * h := by
            push_cast; ring
          rw [hadd, survivalProb_add_eq_integral hkV hh_pos ht_pos w, ← integral_const_mul]
          have hint_D := iterOp_integrableOn hkD hU_open.measurableSet sdiff_subset hh_pos (k + 1)
            hgB_meas hgB_nn zero_le_one hgB_le1 w
          have hs_meas : Measurable (fun y ↦ survivalProb (pD V) V (((k + 1 : ℕ) : ℝ) * h) y
              volume) :=
            (hkV.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
              |>.integral_prod_right'.measurable
          have hint_V : IntegrableOn
              (fun y ↦ c_B * h * (pD V h w y * survivalProb (pD V) V (((k + 1 : ℕ) : ℝ) * h) y
                volume)) V volume := by
            refine ((hkV.integrableOn hh_pos w).const_mul (c_B * h)).mono'
              (measurable_const.mul ((hkV.measurable.comp (measurable_const.prodMk
                (measurable_const.prodMk measurable_id))).mul hs_meas)).aestronglyMeasurable
              (ae_of_all _ fun y ↦ ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (hkV.nonneg hh_pos w y)
                (hkV.survivalProb_nonneg ht_pos y)))]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (hkV.nonneg hh_pos w y) (hkV.survivalProb_le_one ht_pos y))
              (by positivity)
          change ∫ y in V, c_B * h * (pD V h w y *
              survivalProb (pD V) V (((k + 1 : ℕ) : ℝ) * h) y volume) ≤
            ∫ y in U, pD D h w y * iterOp (pD D) U h (k + 1) gB y
          calc ∫ y in V, c_B * h * (pD V h w y *
                survivalProb (pD V) V (((k + 1 : ℕ) : ℝ) * h) y volume)
              ≤ ∫ y in V, pD D h w y * iterOp (pD D) U h (k + 1) gB y :=
                setIntegral_mono_on hint_V (hint_D.mono_set hV_sub_U) hV_open.measurableSet
                  fun y hy ↦ by
                    rw [show c_B * h * (pD V h w y *
                      survivalProb (pD V) V (((k + 1 : ℕ) : ℝ) * h) y volume) =
                      pD V h w y * (c_B * h *
                        survivalProb (pD V) V (((k + 1 : ℕ) : ℝ) * h) y volume) by ring]
                    exact mul_le_mul
                      (hsys.killedFamily.le_of_subset hV_open hD_open hV_sub_D hh_pos w y)
                      (ih y hy)
                      (mul_nonneg (by positivity) (hkV.survivalProb_nonneg ht_pos y))
                      (hkD.nonneg hh_pos w y)
            _ ≤ ∫ y in U, pD D h w y * iterOp (pD D) U h (k + 1) gB y :=
                setIntegral_mono_set hint_D
                  (ae_of_all _ fun y ↦ mul_nonneg (hkD.nonneg hh_pos w y)
                    (iterOp_nonneg (hkD.nonneg hh_pos) U (k + 1) hgB_nn y))
                  hV_sub_U.eventuallySubset
    have hsum_lb : ((N - 1 : ℕ) : ℝ) * (c_B * h * survivalProb (pD V) V s z volume) ≤
        ∑ k ∈ Finset.range N, iterOp (pD D) U h k gB z := by
      have hterm : ∀ k ∈ Finset.range (N - 1),
          c_B * h * survivalProb (pD V) V s z volume ≤ iterOp (pD D) U h (k + 1) gB z := by
        intro k hk_mem
        have hk_lt : k + 1 ≤ N := by
          have := Finset.mem_range.mp hk_mem; omega
        have htime_le : ((k + 1 : ℕ) : ℝ) * h ≤ s := by
          calc ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lt) hh_pos.le
            _ = s := by dsimp only [h]; field_simp [hN_pos.ne']
        exact (mul_le_mul_of_nonneg_left
          (hkV.survivalProb_antitone_time (by positivity) htime_le z) (by positivity)).trans
          (hstep_k k z hzV)
      have h1 : ((N - 1 : ℕ) : ℝ) * (c_B * h * survivalProb (pD V) V s z volume) ≤
          ∑ k ∈ Finset.range (N - 1), iterOp (pD D) U h (k + 1) gB z := by
        calc ((N - 1 : ℕ) : ℝ) * (c_B * h * survivalProb (pD V) V s z volume)
            = ∑ _k ∈ Finset.range (N - 1), (c_B * h * survivalProb (pD V) V s z volume) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.range (N - 1), iterOp (pD D) U h (k + 1) gB z :=
              Finset.sum_le_sum hterm
      have hN_eq : N = (N - 1) + 1 := by omega
      have h2 : ∑ k ∈ Finset.range (N - 1), iterOp (pD D) U h (k + 1) gB z ≤
          ∑ k ∈ Finset.range N, iterOp (pD D) U h k gB z := by
        conv_rhs => rw [hN_eq, Finset.sum_range_succ']
        have h0 : iterOp (pD D) U h 0 gB z = gB z := rfl
        rw [h0]
        linarith [hgB_nn z]
      exact h1.trans h2
    have hsum_ub := iterOp_sum_le_groundState hsys hD_open hU_open.measurableSet hB_meas
      sdiff_subset hB_sub_D disjoint_sdiff_self_left heig_pos hmB_pos hφ_meas hφ_nn hφ_bdd hφ_lb
      hφ_eigt hh_pos N z (hV_sub_D hzV)
    have hcoeff : c_B * s / 2 ≤ ((N - 1 : ℕ) : ℝ) * (c_B * h) := by
      have hNm1 : (N : ℝ) / 2 ≤ ((N - 1 : ℕ) : ℝ) := by
        have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
        have h2 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        linarith
      calc c_B * s / 2 = ((N : ℝ) / 2) * (c_B * h) := by dsimp only [h]; field_simp [hN_pos.ne']
        _ ≤ ((N - 1 : ℕ) : ℝ) * (c_B * h) := mul_le_mul_of_nonneg_right hNm1 (by positivity)
    have hfinal : (c_B * s / 2) * survivalProb (pD V) V s z volume ≤ m_B⁻¹ * φ z := by
      calc (c_B * s / 2) * survivalProb (pD V) V s z volume
          ≤ (((N - 1 : ℕ) : ℝ) * (c_B * h)) * survivalProb (pD V) V s z volume :=
            mul_le_mul_of_nonneg_right hcoeff (hkV.survivalProb_nonneg hs z)
        _ = ((N - 1 : ℕ) : ℝ) * (c_B * h * survivalProb (pD V) V s z volume) := by ring
        _ ≤ m_B⁻¹ * φ z := hsum_lb.trans hsum_ub
    have hden_pos : 0 < c_B * s / 2 := by positivity
    calc survivalProb (pD V) V s z volume
        = (c_B * s / 2)⁻¹ * ((c_B * s / 2) * survivalProb (pD V) V s z volume) := by
          field_simp [hden_pos.ne']
      _ ≤ (c_B * s / 2)⁻¹ * (m_B⁻¹ * φ z) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
      _ = (2 / (m_B * c_B * s)) * φ z := by field_simp [hmB_pos.ne', hcB_pos.ne', hs.ne']
  obtain ⟨V, hV, hV_union⟩ := exists_compactClosure_exhaustion hU_open
  have htend := (hsys.exhaustion_tendsto hU_open V hV hV_union hs x).1
  have hx_mem : ∃ i₀, x ∈ V i₀ := mem_iUnion.mp (hV_union.symm ▸ hxU)
  obtain ⟨i₀, hi₀⟩ := hx_mem
  have hV_mono : ∀ i j, i ≤ j → V i ⊆ V j := fun i j hij ↦
    monotone_nat_of_le_succ (fun k ↦ subset_closure.trans (hV k).2.2.1) hij
  have hev : ∀ᶠ i in atTop,
      survivalProb (pD (V i)) (V i) s x volume ≤ (2 / (m_B * c_B * s)) * φ x := by
    refine Filter.eventually_atTop.mpr ⟨i₀, fun i hi ↦ ?_⟩
    exact hV_bound (hV i).1 ((hV i).2.2.1.trans (hV (i + 1)).2.2.2) x (hV_mono i₀ i hi hi₀)
  exact le_of_tendsto htend hev

/-! ### Shifted Multi-Step Markov Chain and Dyadic Optional Stopping -/

private lemma markov_multistep_lintegral_shifted
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {L : ℕ} (r : Fin L → ℝ) {s₀ dt : ℝ} (hs₀ : 0 ≤ s₀) (hdt : 0 < dt)
    (hr : ∀ a, 0 ≤ r a ∧ r a ≤ s₀)
    (C : Fin L → Set (EuclideanSpace ℝ (Fin d))) (hC : ∀ a, MeasurableSet (C a))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : MeasurableSet W)
    (K : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω in {ω | ∀ a : Fin L, X (r a) ω ∈ C a} ∩
        {ω | ∀ b : Fin K, X (s₀ + ((b.1 + 1 : ℕ) : ℝ) * dt) ω ∈ W},
        f (X (s₀ + (K : ℕ) * dt) ω) ∂(prob x) =
      ∫⁻ ω in {ω | ∀ a : Fin L, X (r a) ω ∈ C a},
        chainLIntegral p W dt K f (X s₀ ω) ∂(prob x) := by
  have hp_amb := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  let E : Set Ω := {ω | ∀ a : Fin L, X (r a) ω ∈ C a}
  induction K generalizing f with
  | zero =>
      have huniv :
          ({ω | ∀ b : Fin 0, X (s₀ + ((b.1 + 1 : ℕ) : ℝ) * dt) ω ∈ W} : Set Ω) = univ :=
        by ext ω; simp
      rw [huniv, inter_univ]
      have h0 : ∀ u, chainLIntegral p W dt 0 f u = f u := fun _ ↦ rfl
      simp [h0]
  | succ K ih =>
      let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        fun u ↦ ∫⁻ y in W, ENNReal.ofReal (p dt u y) * f y
      have hg_meas : Measurable g :=
        (((hp_amb.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul
          (hf.comp measurable_snd)).lintegral_prod_right'
      have hset :
          E ∩ {ω | ∀ b : Fin (K + 1), X (s₀ + ((b.1 + 1 : ℕ) : ℝ) * dt) ω ∈ W} =
          (E ∩ {ω | ∀ b : Fin K, X (s₀ + ((b.1 + 1 : ℕ) : ℝ) * dt) ω ∈ W}) ∩
            (X (s₀ + ((K + 1 : ℕ) : ℝ) * dt) ⁻¹' W) := by
        ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
        constructor
        · rintro ⟨hE, hW'⟩; exact ⟨⟨hE, fun b ↦ hW' b.castSucc⟩, hW' (Fin.last K)⟩
        · rintro ⟨⟨hE, hWK⟩, hlast⟩; exact ⟨hE, fun b ↦ Fin.lastCases hlast hWK b⟩
      rw [hset, inter_comm, ← Measure.restrict_restrict (hsys.measurable_X (by positivity) hW),
        ← lintegral_indicator (hsys.measurable_X (by positivity) hW)]
      have hfn : (fun ω ↦ (X (s₀ + ((K + 1 : ℕ) : ℝ) * dt) ⁻¹' W).indicator
          (fun ω' ↦ f (X (s₀ + ((K + 1 : ℕ) : ℝ) * dt) ω')) ω) =
          fun ω ↦ (W.indicator f) (X ((s₀ + (K : ℕ) * dt) + dt) ω) := by
        ext ω
        rw [show s₀ + ((K + 1 : ℕ) : ℝ) * dt = (s₀ + (K : ℕ) * dt) + dt by
          push_cast; ring]
        by_cases hm : X ((s₀ + (K : ℕ) * dt) + dt) ω ∈ W <;> simp [hm]
      rw [hfn]
      let r' : Fin (L + K) → ℝ :=
        Fin.append r (fun b : Fin K ↦ s₀ + ((b.1 + 1 : ℕ) : ℝ) * dt)
      let C' : Fin (L + K) → Set (EuclideanSpace ℝ (Fin d)) := Fin.append C (fun _ ↦ W)
      have hcomb : E ∩ {ω | ∀ b : Fin K, X (s₀ + ((b.1 + 1 : ℕ) : ℝ) * dt) ω ∈ W} =
          {ω | ∀ i : Fin (L + K), X (r' i) ω ∈ C' i} := by
        ext ω; simp only [E, mem_inter_iff, mem_ofPred_eq, r', C']
        constructor
        · rintro ⟨h1, h2⟩ i
          exact Fin.addCases (fun a ↦ by simpa [Fin.append_left] using h1 a)
            (fun b ↦ by simpa [Fin.append_right] using h2 b) i
        · intro hall
          refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
          · simpa [Fin.append_left] using hall (Fin.castAdd K a)
          · simpa [Fin.append_right] using hall (Fin.natAdd L b)
      have hC'_m : ∀ i, MeasurableSet (C' i) := fun i ↦
        Fin.addCases (fun a ↦ by simpa [C', Fin.append_left] using hC a)
          (fun b ↦ by simpa [C', Fin.append_right] using hW) i
      have hr'_bd : ∀ i, 0 ≤ r' i ∧ r' i ≤ s₀ + (K : ℕ) * dt := fun i ↦
        Fin.addCases (fun a ↦ by
            simp only [r', Fin.append_left]
            exact ⟨(hr a).1, (hr a).2.trans
              (by linarith [(show (0 : ℝ) ≤ (K : ℕ) * dt by positivity)])⟩)
          (fun b ↦ by
            simp only [r', Fin.append_right]
            exact ⟨by positivity, add_le_add le_rfl
              (mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Nat.succ_le_of_lt b.isLt)) hdt.le)⟩) i
      rw [hcomb, markov_cylinder_lintegral hsys r' (by positivity) hdt hr'_bd C' hC'_m x
        (hf.indicator hW), ← hcomb]
      have hinner : ∀ ω, (∫⁻ y, ENNReal.ofReal (p dt (X (s₀ + (K : ℕ) * dt) ω) y) *
          W.indicator f y) = g (X (s₀ + (K : ℕ) * dt) ω) := fun ω ↦ by
        dsimp only [g]
        rw [← lintegral_indicator hW]
        congr 1; ext y; by_cases hy : y ∈ W <;> simp [hy]
      simp_rw [hinner]
      rw [ih hg_meas]
      refine lintegral_congr fun ω ↦ ?_
      have hsucc : ∀ k (u : EuclideanSpace ℝ (Fin d)),
          chainLIntegral p W dt k g u = chainLIntegral p W dt (k + 1) f u := by
        intro k
        induction k with
        | zero => intro u; rfl
        | succ m ihm =>
            intro u
            change (∫⁻ y in W, ENNReal.ofReal (p dt u y) * chainLIntegral p W dt m g y) =
              ∫⁻ y in W, ENNReal.ofReal (p dt u y) * chainLIntegral p W dt (m + 1) f y
            exact lintegral_congr fun y ↦ congrArg _ (ihm y)
      exact hsucc K (X s₀ ω)

private lemma killed_transition_lintegral
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {h : ℝ} (hh : 0 < h) (u : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in {ω | ENNReal.ofReal h < exitTime D ω ∧ X h ω ∈ D}, g (X h ω) ∂(prob u) =
      ∫⁻ y in D, ENNReal.ofReal (pD D h u y) * g y := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have : IsProbabilityMeasure (prob u) := hsys.isProbabilityMeasure u
  let E : Set Ω := {ω | ENNReal.ofReal h < exitTime D ω ∧ X h ω ∈ D}
  have hXh : Measurable (X h) := hsys.measurable_X hh.le
  have hker : Measurable (fun y ↦ ENNReal.ofReal (pD D h u y)) :=
    (hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      |>.ennreal_ofReal
  have hind : ∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B →
      ∫⁻ ω in E, B.indicator 1 (X h ω) ∂(prob u) =
        ∫⁻ y in D, ENNReal.ofReal (pD D h u y) * B.indicator 1 y := by
    intro B hB
    have hlhs : ∫⁻ ω in E, B.indicator 1 (X h ω) ∂(prob u) =
        prob u {ω | ENNReal.ofReal h < exitTime D ω ∧ X h ω ∈ B ∩ D} := by
      have hfn : (fun ω ↦ B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (X h ω)) =
          (X h ⁻¹' B).indicator 1 := by ext ω; by_cases hm : X h ω ∈ B <;> simp [hm]
      rw [hfn, lintegral_indicator (hXh hB)]
      simp only [Pi.one_apply, setLIntegral_one, Measure.restrict_apply (hXh hB)]
      congr 1; ext ω; simp [E, and_assoc, and_comm]
    have hrhs : ∫⁻ y in D, ENNReal.ofReal (pD D h u y) * B.indicator 1 y =
        ENNReal.ofReal (∫ y in B ∩ D, pD D h u y) := by
      have hfn : (fun y ↦ ENNReal.ofReal (pD D h u y) * B.indicator 1 y) =
          B.indicator (fun y ↦ ENNReal.ofReal (pD D h u y)) := by
        ext y; by_cases hy : y ∈ B <;> simp [hy]
      rw [hfn, lintegral_indicator hB, Measure.restrict_restrict hB,
        ← ofReal_integral_eq_lintegral_ofReal ((hk.integrableOn hh u).mono_set inter_subset_right)
          (ae_of_all _ fun y ↦ hk.nonneg hh u y)]
    rw [hlhs, hrhs]
    have hlaw := hsys.killed_transition_law hD (hB.inter hD.measurableSet) inter_subset_right hh u
    rw [measureReal_def] at hlaw
    rw [← hlaw, ENNReal.ofReal_toReal (measure_ne_top (prob u) _)]
  have hbase : ∀ (c : ℝ≥0∞) (B : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet B →
      ∫⁻ ω in E, B.indicator (Function.const _ c) (X h ω) ∂(prob u) =
        ∫⁻ y in D, ENNReal.ofReal (pD D h u y) * B.indicator (Function.const _ c) y := by
    intro c B hB
    have h1 : ∀ z, B.indicator (Function.const _ c) z = c * B.indicator 1 z := fun z ↦ by
      by_cases hz : z ∈ B <;> simp [hz]
    simp_rw [h1]
    have h1m : Measurable (fun ω ↦ B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (X h ω)) :=
      (measurable_const.indicator hB).comp hXh
    have h2m : Measurable (fun y ↦ ENNReal.ofReal (pD D h u y) *
        B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) y) :=
      hker.mul (measurable_const.indicator hB)
    rw [lintegral_const_mul c h1m, hind B hB, ← lintegral_const_mul c h2m]
    exact lintegral_congr fun y ↦ mul_left_comm _ _ _
  have hsf : ∀ s : SimpleFunc (EuclideanSpace ℝ (Fin d)) ℝ≥0∞,
      ∫⁻ ω in E, s (X h ω) ∂(prob u) =
        ∫⁻ y in D, ENNReal.ofReal (pD D h u y) * s y := by
    intro s
    refine SimpleFunc.induction (fun c B hB ↦ ?_) (fun s₁ s₂ _ ih₁ ih₂ ↦ ?_) s
    · simpa only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
        FunLike.coe_zero, Set.piecewise_eq_indicator] using hbase c B hB
    · simp only [FunLike.coe_add, Pi.add_apply, mul_add]
      have h1m : Measurable (fun ω ↦ s₁ (X h ω)) := s₁.measurable.comp hXh
      have h2m : Measurable (fun y ↦ ENNReal.ofReal (pD D h u y) * s₁ y) :=
        hker.mul s₁.measurable
      rw [lintegral_add_left h1m, ih₁, ih₂, ← lintegral_add_left h2m]
  have hmono := SimpleFunc.monotone_eapprox g
  have hl : (∫⁻ ω in E, g (X h ω) ∂(prob u)) =
      ⨆ n, ∫⁻ ω in E, SimpleFunc.eapprox g n (X h ω) ∂(prob u) := by
    have hml : ∀ n, Measurable (fun ω ↦ SimpleFunc.eapprox g n (X h ω)) :=
      fun n ↦ (SimpleFunc.eapprox g n).measurable.comp hXh
    rw [← lintegral_iSup hml (fun m n hmn ω ↦ hmono hmn (X h ω))]
    congr 1; ext ω; exact (SimpleFunc.iSup_eapprox_apply hg (X h ω)).symm
  have hr : (∫⁻ y in D, ENNReal.ofReal (pD D h u y) * g y) =
      ⨆ n, ∫⁻ y in D, ENNReal.ofReal (pD D h u y) * SimpleFunc.eapprox g n y := by
    have hmr : ∀ n, Measurable (fun y ↦ ENNReal.ofReal (pD D h u y) * SimpleFunc.eapprox g n y) :=
      fun n ↦ hker.mul (SimpleFunc.eapprox g n).measurable
    rw [← lintegral_iSup hmr (fun m n hmn y ↦ mul_le_mul' le_rfl (hmono hmn y))]
    congr 1; ext y; rw [← ENNReal.mul_iSup]
    exact congrArg (_ * ·) (SimpleFunc.iSup_eapprox_apply hg y).symm
  rw [hl, hr]
  exact iSup_congr fun n ↦ hsf (SimpleFunc.eapprox g n)

private noncomputable def stepOp
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) (m : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (u : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  chainLIntegral p W (h / (2 : ℝ) ^ m) (2 ^ m) g u

private lemma stepOp_measurable
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : Measurable (fun w : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p w.1 w.2.1 w.2.2))
    (W : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) (m : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (stepOp p W h m g) := by
  unfold stepOp
  generalize (2 ^ m : ℕ) = k
  induction k with
  | zero => exact hg
  | succ k ih =>
      exact (((hp.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul
        (ih.comp measurable_snd)).lintegral_prod_right'

private lemma stepOp_eq_lintegral
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : MeasurableSet W)
    {h : ℝ} (hh : 0 < h) (m : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : Measurable g) (u : EuclideanSpace ℝ (Fin d)) :
    stepOp p W h m g u =
      ∫⁻ ω in
        {ω | ∀ r : Fin (2 ^ m), X (((r.1 + 1 : ℕ) : ℝ) * (h / (2 : ℝ) ^ m)) ω ∈ W},
        g (X h ω) ∂(prob u) := by
  have heq : ((2 ^ m : ℕ) : ℝ) * (h / (2 : ℝ) ^ m) = h := by
    push_cast; field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]
  rw [stepOp, ← markov_multistep_lintegral hsys hW (div_pos hh (by positivity)) (2 ^ m) hg u, heq]

private lemma stepOp_le_one
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : MeasurableSet W)
    {h : ℝ} (hh : 0 < h) (m : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : Measurable g) (hg1 : ∀ y, g y ≤ 1) (u : EuclideanSpace ℝ (Fin d)) :
    stepOp p W h m g u ≤ 1 := by
  have : IsProbabilityMeasure (prob u) := hsys.isProbabilityMeasure u
  rw [stepOp_eq_lintegral hsys hW hh m hg u]
  let S := {ω | ∀ r : Fin (2 ^ m), X (((r.1 + 1 : ℕ) : ℝ) * (h / (2 : ℝ) ^ m)) ω ∈ W}
  calc ∫⁻ ω in S, g (X h ω) ∂(prob u)
      ≤ ∫⁻ _ω in S,
        1 ∂(prob u) := lintegral_mono fun ω ↦ hg1 (X h ω)
    _ ≤ prob u univ := by rw [setLIntegral_one]; exact measure_mono (subset_univ _)
    _ = 1 := measure_univ

private lemma stepOp_mono_fun
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) (m : ℕ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hfg : ∀ y, g₁ y ≤ g₂ y)
    (u : EuclideanSpace ℝ (Fin d)) :
    stepOp p W h m g₁ u ≤ stepOp p W h m g₂ u := by
  dsimp only [stepOp]
  generalize (2 ^ m : ℕ) = k
  induction k generalizing u with
  | zero => exact hfg u
  | succ k ih => exact lintegral_mono fun y ↦ mul_le_mul' le_rfl (ih y)

private lemma stepOp_antitone_level
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : MeasurableSet W)
    {h : ℝ} (hh : 0 < h) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g)
    (u : EuclideanSpace ℝ (Fin d)) :
    Antitone (fun m ↦ stepOp p W h m g u) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  rw [stepOp_eq_lintegral hsys hW hh (m + 1) hg u, stepOp_eq_lintegral hsys hW hh m hg u]
  refine lintegral_mono_set fun ω hω r ↦ ?_
  have hr : 2 * r.1 + 1 < 2 ^ (m + 1) := by
    have := r.2; rw [pow_succ']; omega
  have heq : (((2 * r.1 + 1 + 1 : ℕ) : ℝ) * (h / (2 : ℝ) ^ (m + 1))) =
      ((r.1 + 1 : ℕ) : ℝ) * (h / (2 : ℝ) ^ m) := by
    rw [pow_succ']; push_cast; ring
  have hmem := hω ⟨2 * r.1 + 1, hr⟩
  rwa [heq] at hmem

private lemma stepOp_iInf_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D W : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hW : IsOpen W)
    (hW_cl : closure W ⊆ D) {h : ℝ} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) (hg1 : ∀ y, g y ≤ 1)
    (u : EuclideanSpace ℝ (Fin d)) :
    ⨅ m, stepOp p W h m g u ≤ ∫⁻ y in D, ENNReal.ofReal (pD D h u y) * g y := by
  have : IsProbabilityMeasure (prob u) := hsys.isProbabilityMeasure u
  let S : ℕ → Set Ω := fun m ↦
    {ω | ∀ r : Fin (2 ^ m), X (((r.1 + 1 : ℕ) : ℝ) * (h / (2 : ℝ) ^ m)) ω ∈ W}
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m ↦ by
    have heq : S m = ⋂ r : Fin (2 ^ m),
        X (((r.1 + 1 : ℕ) : ℝ) * (h / (2 : ℝ) ^ m)) ⁻¹' W := by ext ω; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun r : Fin (2 ^ m) ↦
      hsys.measurable_X (by positivity) hW.measurableSet
  have hS_anti : Antitone S := antitone_nat_of_succ_le fun m ω hω r ↦ by
    have hr : 2 * r.1 + 1 < 2 ^ (m + 1) := by have := r.2; rw [pow_succ']; omega
    have heq : (((2 * r.1 + 1 + 1 : ℕ) : ℝ) * (h / (2 : ℝ) ^ (m + 1))) =
        ((r.1 + 1 : ℕ) : ℝ) * (h / (2 : ℝ) ^ m) := by rw [pow_succ']; push_cast; ring
    have hmem := hω ⟨2 * r.1 + 1, hr⟩
    rwa [heq] at hmem
  let fn : ℕ → Ω → ℝ≥0∞ := fun m ω ↦ (S m).indicator (fun ω' ↦ g (X h ω')) ω
  have hfn_meas : ∀ m, Measurable (fn m) := fun m ↦
    (hg.comp (hsys.measurable_X hh.le)).indicator (hS_meas m)
  have hfn_anti : Antitone fn := fun m₁ m₂ hm ω ↦ by
    dsimp only [fn]
    by_cases h2 : ω ∈ S m₂
    · simp [h2, hS_anti hm h2]
    · simp [h2]
  have hfn0_fin : ∫⁻ ω, fn 0 ω ∂(prob u) ≠ ⊤ := by
    have hle : ∫⁻ ω, fn 0 ω ∂(prob u) ≤ 1 := by
      rw [show ∫⁻ ω, fn 0 ω ∂(prob u) = stepOp p W h 0 g u by
        rw [stepOp_eq_lintegral hsys hW.measurableSet hh 0 hg u, lintegral_indicator (hS_meas 0)]]
      exact stepOp_le_one hsys hW.measurableSet hh 0 hg hg1 u
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hiInf_eq :
      ⨅ m, stepOp p W h m g u = ∫⁻ ω in (⋂ m, S m), g (X h ω) ∂(prob u) := by
    have h1 : ∀ m, stepOp p W h m g u = ∫⁻ ω, fn m ω ∂(prob u) := fun m ↦ by
      rw [stepOp_eq_lintegral hsys hW.measurableSet hh m hg u, lintegral_indicator (hS_meas m)]
    simp_rw [h1]
    rw [← lintegral_iInf hfn_meas hfn_anti hfn0_fin,
      ← lintegral_indicator (MeasurableSet.iInter hS_meas)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hmem : ω ∈ ⋂ m, S m
    · rw [Set.indicator_of_mem hmem]
      have hall : ∀ m, fn m ω = g (X h ω) := fun m ↦
        Set.indicator_of_mem (mem_iInter.mp hmem m) _
      simp [hall]
    · rw [Set.indicator_of_notMem hmem]
      obtain ⟨m₀, hm₀⟩ := by simpa [mem_iInter] using hmem
      exact le_antisymm
        ((iInf_le (fun m ↦ fn m ω) m₀).trans_eq (Set.indicator_of_notMem hm₀ _))
        bot_le
  have hae_sub : ∀ᵐ ω ∂(prob u), ω ∈ (⋂ m, S m) →
      ENNReal.ofReal h < exitTime D ω ∧ X h ω ∈ D := by
    filter_upwards [hsys.ae_start_rightCont u, hsys.ae_exitTime_eq_sInf hD u] with
      ω ⟨_, hrc⟩ hτ hgrid
    have hXhW : X h ω ∈ W := by
      have := mem_iInter.mp hgrid 0 ⟨0, by norm_num⟩
      simpa using this
    have hXhD : X h ω ∈ D := hW_cl (subset_closure hXhW)
    have hstay_le : ∀ r ∈ Icc (0 : ℝ) h, X r ω ∈ D := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · exact hXhD
      · refine hW_cl (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hrc r hr.1) ε hε
        obtain ⟨m, hm⟩ := exists_nat_gt (h / min δ (h - r))
        have h2m : h / min δ (h - r) < (2 : ℝ) ^ m := by
          have : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
          linarith
        let dt : ℝ := h / (2 : ℝ) ^ m
        have hdt_pos : 0 < dt := div_pos hh (by positivity)
        have hdt_lt : dt < min δ (h - r) := by
          dsimp only [dt]
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ (lt_min hδ_pos (sub_pos.mpr hlt))] at h2m
          linarith
        let k : ℕ := Nat.floor (r / dt)
        have hk_le : (k : ℝ) * dt ≤ r :=
          (le_div_iff₀ hdt_pos).mp (Nat.floor_le (div_nonneg hr.1 hdt_pos.le))
        have hr_lt : r < ((k + 1 : ℕ) : ℝ) * dt := by
          have := (div_lt_iff₀ hdt_pos).mp (Nat.lt_floor_add_one (r / dt))
          push_cast; linarith
        have hu_lt : ((k + 1 : ℕ) : ℝ) * dt < h := by
          have : ((k + 1 : ℕ) : ℝ) * dt = (k : ℝ) * dt + dt := by push_cast; ring
          linarith [hdt_lt.trans_le (min_le_right _ _)]
        have hk_lt : k < 2 ^ m := by
          have h1 : ((k + 1 : ℕ) : ℝ) * dt < (2 : ℝ) ^ m * dt := by
            simpa [dt, mul_div_cancel₀ h (by positivity : (2 : ℝ) ^ m ≠ 0)] using hu_lt
          have h2 : ((k + 1 : ℕ) : ℝ) < (2 : ℝ) ^ m := (mul_lt_mul_iff_left₀ hdt_pos).mp h1
          have h3 : k + 1 < 2 ^ m := by exact_mod_cast h2
          omega
        have hdist : dist (((k + 1 : ℕ) : ℝ) * dt) r < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          have : ((k + 1 : ℕ) : ℝ) * dt = (k : ℝ) * dt + dt := by push_cast; ring
          linarith [hdt_lt.trans_le (min_le_left _ _)]
        exact ⟨X (((k + 1 : ℕ) : ℝ) * dt) ω, mem_iInter.mp hgrid m ⟨k, hk_lt⟩,
          by rw [dist_comm]; exact hδ hr_lt.le hdist⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp hD (X h ω) hXhD
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
      Metric.continuousWithinAt_iff.mp (hrc h hh.le) δ₁ hδ₁_pos
    have hge_inf : ENNReal.ofReal (h + δ₂) ≤ exitTime D ω := by
      rw [hτ]
      refine le_sInf ?_
      rintro q ⟨r, hr0, rfl, hnot⟩
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra hlt; push Not at hlt
      rcases le_or_gt r h with hle | hgt
      · exact hnot (hstay_le r ⟨hr0, hle⟩)
      · exact hnot (hδ₁ (hδ₂ hgt.le
          (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)))
    exact ⟨((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
      (by linarith)).trans_le hge_inf, hXhD⟩
  rw [hiInf_eq, ← killed_transition_lintegral hsys hD hh u hg]
  have hE_meas : MeasurableSet {ω | ENNReal.ofReal h < exitTime D ω ∧ X h ω ∈ D} :=
    ((hsys.measurable_exitTime hD) measurableSet_Ioi).inter
      (hsys.measurable_X hh.le hD.measurableSet)
  rw [← lintegral_indicator (MeasurableSet.iInter hS_meas), ← lintegral_indicator hE_meas]
  refine lintegral_mono_ae ?_
  filter_upwards [hae_sub] with ω hω
  by_cases hmem : ω ∈ ⋂ m, S m
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hω hmem)]
  · rw [Set.indicator_of_notMem hmem]; exact bot_le

private noncomputable def FChain
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (W U' B' : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) (m : ℕ) :
    ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞
  | 0, u => stepOp p W h m (B'.indicator 1) u
  | j + 1, u => stepOp p W h m (U'.indicator (FChain p W U' B' h m j)) u

private lemma FChain_measurable
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : Measurable (fun w : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p w.1 w.2.1 w.2.2))
    {W U' B' : Set (EuclideanSpace ℝ (Fin d))} (hU' : MeasurableSet U') (hB' : MeasurableSet B')
    (h : ℝ) (m j : ℕ) :
    Measurable (FChain p W U' B' h m j) := by
  induction j with
  | zero => exact stepOp_measurable hp W h m (measurable_const.indicator hB')
  | succ j ih => exact stepOp_measurable hp W h m (ih.indicator hU')

private lemma FChain_le_one
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {W U' B' : Set (EuclideanSpace ℝ (Fin d))} (hW : MeasurableSet W)
    (hU' : MeasurableSet U') (hB' : MeasurableSet B')
    {h : ℝ} (hh : 0 < h) (m j : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    FChain p W U' B' h m j u ≤ 1 := by
  have hp_m := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient.measurable
  induction j generalizing u with
  | zero =>
      exact stepOp_le_one hsys hW hh m (measurable_const.indicator hB')
        (fun y ↦ by by_cases hy : y ∈ B' <;> simp [hy]) u
  | succ j ih =>
      exact stepOp_le_one hsys hW hh m ((FChain_measurable hp_m hU' hB' h m j).indicator hU')
        (fun y ↦ by by_cases hy : y ∈ U' <;> simp [hy, ih y]) u

private lemma FChain_antitone_level
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {W U' B' : Set (EuclideanSpace ℝ (Fin d))} (hW : MeasurableSet W)
    (hU' : MeasurableSet U') (hB' : MeasurableSet B')
    {h : ℝ} (hh : 0 < h) (j : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    Antitone (fun m ↦ FChain p W U' B' h m j u) := by
  have hp_m := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient.measurable
  induction j generalizing u with
  | zero =>
      exact stepOp_antitone_level hsys hW hh (measurable_const.indicator hB') u
  | succ j ih =>
      intro m₁ m₂ hm
      dsimp only [FChain]
      have h1 : stepOp p W h m₂ (U'.indicator (FChain p W U' B' h m₂ j)) u ≤
          stepOp p W h m₂ (U'.indicator (FChain p W U' B' h m₁ j)) u :=
        stepOp_mono_fun p W h m₂ (fun y ↦ by
          by_cases hy : y ∈ U'
          · simp only [Set.indicator_of_mem hy]; exact ih y hm
          · simp only [Set.indicator_of_notMem hy, le_rfl]) u
      have h2 : stepOp p W h m₂ (U'.indicator (FChain p W U' B' h m₁ j)) u ≤
          stepOp p W h m₁ (U'.indicator (FChain p W U' B' h m₁ j)) u :=
        stepOp_antitone_level hsys hW hh ((FChain_measurable hp_m hU' hB' h m₁ j).indicator hU') u
          hm
      exact h1.trans h2

private lemma markov_block_lintegral
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {W U' : Set (EuclideanSpace ℝ (Fin d))} (hW : MeasurableSet W) (hU' : MeasurableSet U')
    {h : ℝ} (hh : 0 < h) (m j : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω in {ω | (∀ i : Fin j, X (((i.1 + 1 : ℕ) : ℝ) * h) ω ∈ U') ∧
        (∀ r : Fin ((j + 1) * 2 ^ m),
          X (((r.1 + 1 : ℕ) : ℝ) * (h / (2 : ℝ) ^ m)) ω ∈ W)},
        f (X (((j + 1 : ℕ) : ℝ) * h) ω) ∂(prob x) =
      Nat.rec (stepOp p W h m)
        (fun _ prev g u ↦ stepOp p W h m (U'.indicator (prev g)) u) j f x := by
  have hp_m := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient.measurable
  let dt : ℝ := h / (2 : ℝ) ^ m
  have hdt_pos : 0 < dt := div_pos hh (by positivity)
  have h2m_dt : ((2 ^ m : ℕ) : ℝ) * dt = h := by
    dsimp only [dt]; push_cast; field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]
  have hcomm : ∀ k (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
      (u : EuclideanSpace ℝ (Fin d)),
      Nat.rec (stepOp p W h m) (fun _ prev g' u' ↦ stepOp p W h m (U'.indicator (prev g')) u') k
        (U'.indicator (stepOp p W h m g)) u =
      stepOp p W h m (U'.indicator (Nat.rec (stepOp p W h m)
        (fun _ prev g' u' ↦ stepOp p W h m (U'.indicator (prev g')) u') k g)) u := by
    intro k
    induction k with
    | zero => intro g u; rfl
    | succ k ihk =>
        intro g u; dsimp only
        have heq : (fun y ↦ U'.indicator (Nat.rec (stepOp p W h m)
            (fun _ prev g' u' ↦ stepOp p W h m (U'.indicator (prev g')) u') k
            (U'.indicator (stepOp p W h m g))) y) =
            fun y ↦ U'.indicator (stepOp p W h m (U'.indicator (Nat.rec (stepOp p W h m)
              (fun _ prev g' u' ↦ stepOp p W h m (U'.indicator (prev g')) u') k g))) y := by
          ext y; by_cases hy : y ∈ U' <;> simp [hy, ihk g y]
        exact congrArg (fun fn ↦ stepOp p W h m fn u) heq
  induction j generalizing f with
  | zero =>
      have hset : {ω | (∀ i : Fin 0, X (((i.1 + 1 : ℕ) : ℝ) * h) ω ∈ U') ∧
          ∀ r : Fin ((0 + 1) * 2 ^ m), X (((r.1 + 1 : ℕ) : ℝ) * dt) ω ∈ W} =
          {ω | ∀ r : Fin (2 ^ m), X (((r.1 + 1 : ℕ) : ℝ) * dt) ω ∈ W} := by
        ext ω; simp only [mem_ofPred_eq]
        exact ⟨fun h1 r ↦ h1.2 ⟨r.1, by simp⟩,
          fun h1 ↦ ⟨fun i ↦ i.elim0, fun r ↦ h1 ⟨r.1, by simpa using r.2⟩⟩⟩
      change ∫⁻ ω in {ω | (∀ i : Fin 0, X (((i.1 + 1 : ℕ) : ℝ) * h) ω ∈ U') ∧
          ∀ r : Fin ((0 + 1) * 2 ^ m), X (((r.1 + 1 : ℕ) : ℝ) * dt) ω ∈ W},
          f (X (((0 + 1 : ℕ) : ℝ) * h) ω) ∂(prob x) = stepOp p W h m f x
      rw [hset, Nat.cast_one, one_mul, stepOp_eq_lintegral hsys hW hh m hf x]
  | succ j ih =>
      let s₀ : ℝ := ((j + 1 : ℕ) : ℝ) * h
      have hs₀_nn : 0 ≤ s₀ := by positivity
      let L : ℕ := (j + 1) + (j + 1) * 2 ^ m
      let r_pre : Fin L → ℝ := Fin.append (fun i : Fin (j + 1) ↦ ((i.1 + 1 : ℕ) : ℝ) * h)
        (fun r : Fin ((j + 1) * 2 ^ m) ↦ ((r.1 + 1 : ℕ) : ℝ) * dt)
      let C_pre : Fin L → Set (EuclideanSpace ℝ (Fin d)) :=
        Fin.append (fun _ : Fin (j + 1) ↦ U') (fun _ : Fin ((j + 1) * 2 ^ m) ↦ W)
      have hC_pre : ∀ a, MeasurableSet (C_pre a) := fun a ↦
        Fin.addCases (fun _ ↦ by simpa [C_pre, Fin.append_left] using hU')
          (fun _ ↦ by simpa [C_pre, Fin.append_right] using hW) a
      have hr_pre : ∀ a, 0 ≤ r_pre a ∧ r_pre a ≤ s₀ := fun a ↦
        Fin.addCases (fun i ↦ by
            simp only [r_pre, Fin.append_left]
            exact ⟨by positivity, mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.succ_le_of_lt i.isLt) hh.le⟩)
          (fun r ↦ by
            simp only [r_pre, Fin.append_right]
            refine ⟨by positivity, ?_⟩
            calc ((r.1 + 1 : ℕ) : ℝ) * dt ≤ (((j + 1) * 2 ^ m : ℕ) : ℝ) * dt :=
                  mul_le_mul_of_nonneg_right
                    (by exact_mod_cast Nat.succ_le_of_lt r.isLt) hdt_pos.le
              _ = s₀ := by rw [Nat.cast_mul, mul_assoc, h2m_dt]) a
      have hsplit : {ω | (∀ i : Fin (j + 1), X (((i.1 + 1 : ℕ) : ℝ) * h) ω ∈ U') ∧
          ∀ r : Fin ((j + 2) * 2 ^ m), X (((r.1 + 1 : ℕ) : ℝ) * dt) ω ∈ W} =
          {ω | ∀ a : Fin L, X (r_pre a) ω ∈ C_pre a} ∩
            {ω | ∀ b : Fin (2 ^ m), X (s₀ + ((b.1 + 1 : ℕ) : ℝ) * dt) ω ∈ W} := by
        ext ω; simp only [mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨hU1, hW1⟩
          refine ⟨fun a ↦ Fin.addCases
              (fun i ↦ by simpa [r_pre, C_pre, Fin.append_left] using hU1 i)
              (fun r ↦ by
                have hr_lt : r.1 < (j + 2) * 2 ^ m := lt_of_lt_of_le r.2
                  (Nat.mul_le_mul_right _ (Nat.le_succ _))
                simpa [r_pre, C_pre, Fin.append_right] using hW1 ⟨r.1, hr_lt⟩) a,
            fun b ↦ ?_⟩
          have hb_lt : (j + 1) * 2 ^ m + b.1 < (j + 2) * 2 ^ m := by
            have := b.2; nlinarith
          have htime : s₀ + ((b.1 + 1 : ℕ) : ℝ) * dt =
              ((((j + 1) * 2 ^ m + b.1) + 1 : ℕ) : ℝ) * dt := by
            dsimp only [s₀]; push_cast
            calc ((j : ℝ) + 1) * h + ((b.1 : ℝ) + 1) * dt
                = ((j : ℝ) + 1) * (((2 ^ m : ℕ) : ℝ) * dt) + ((b.1 : ℝ) + 1) * dt := by
                  rw [h2m_dt]
              _ = (((j : ℝ) + 1) * (2 : ℝ) ^ m + (b.1 : ℝ) + 1) * dt := by push_cast; ring
          rw [htime]
          exact hW1 ⟨(j + 1) * 2 ^ m + b.1, hb_lt⟩
        · rintro ⟨hpre, hpost⟩
          refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
          · have hi := hpre (Fin.castAdd ((j + 1) * 2 ^ m) i)
            simpa only [r_pre, C_pre, Fin.append_left] using hi
          by_cases hr_lt : r.1 < (j + 1) * 2 ^ m
          · have hr' := hpre (Fin.natAdd (j + 1) ⟨r.1, hr_lt⟩)
            simpa only [r_pre, C_pre, Fin.append_right] using hr'
          · push Not at hr_lt
            have hb_lt : r.1 - (j + 1) * 2 ^ m < 2 ^ m := by
              have := r.2
              have hmul : (j + 2) * 2 ^ m = (j + 1) * 2 ^ m + 2 ^ m := by ring
              omega
            have htime : ((r.1 + 1 : ℕ) : ℝ) * dt =
                s₀ + (((r.1 - (j + 1) * 2 ^ m) + 1 : ℕ) : ℝ) * dt := by
              have hr_eq : r.1 = (j + 1) * 2 ^ m + (r.1 - (j + 1) * 2 ^ m) := by omega
              conv_lhs => rw [hr_eq]
              dsimp only [s₀]; push_cast
              calc (((j : ℝ) + 1) * (2 : ℝ) ^ m +
                  ((r.1 - (j + 1) * 2 ^ m : ℕ) : ℝ) + 1) * dt
                  = ((j : ℝ) + 1) * (((2 ^ m : ℕ) : ℝ) * dt) +
                      (((r.1 - (j + 1) * 2 ^ m : ℕ) : ℝ) + 1) * dt := by push_cast; ring
                _ = ((j : ℝ) + 1) * h + (((r.1 - (j + 1) * 2 ^ m : ℕ) : ℝ) + 1) * dt := by
                    rw [h2m_dt]
            rw [htime]
            exact hpost ⟨r.1 - (j + 1) * 2 ^ m, hb_lt⟩
      have ht_end : ((j + 2 : ℕ) : ℝ) * h = s₀ + ((2 ^ m : ℕ) : ℝ) * dt := by
        dsimp only [s₀]; rw [h2m_dt]; push_cast; ring
      change ∫⁻ ω in {ω | (∀ i : Fin (j + 1), X (((i.1 + 1 : ℕ) : ℝ) * h) ω ∈ U') ∧
          ∀ r : Fin ((j + 2) * 2 ^ m), X (((r.1 + 1 : ℕ) : ℝ) * dt) ω ∈ W},
          f (X (((j + 2 : ℕ) : ℝ) * h) ω) ∂(prob x) =
        stepOp p W h m (U'.indicator (Nat.rec (stepOp p W h m)
          (fun _ prev g' u' ↦ stepOp p W h m (U'.indicator (prev g')) u') j f)) x
      rw [hsplit, ht_end,
        markov_multistep_lintegral_shifted hsys r_pre hs₀_nn hdt_pos hr_pre C_pre
        hC_pre hW (2 ^ m) hf x]
      have hpre_split : {ω | ∀ a : Fin L, X (r_pre a) ω ∈ C_pre a} =
          {ω | (∀ i : Fin j, X (((i.1 + 1 : ℕ) : ℝ) * h) ω ∈ U') ∧
            ∀ r : Fin ((j + 1) * 2 ^ m), X (((r.1 + 1 : ℕ) : ℝ) * dt) ω ∈ W} ∩
          (X s₀ ⁻¹' U') := by
        ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
        constructor
        · intro hall
          refine ⟨⟨fun i ↦ ?_, fun r ↦ ?_⟩, ?_⟩
          · simpa [r_pre, C_pre, Fin.append_left] using
              hall (Fin.castAdd ((j + 1) * 2 ^ m) i.castSucc)
          · simpa [r_pre, C_pre, Fin.append_right] using hall (Fin.natAdd (j + 1) r)
          · simpa [r_pre, C_pre, Fin.append_left, s₀] using
              hall (Fin.castAdd ((j + 1) * 2 ^ m) (Fin.last j))
        · rintro ⟨⟨hUj, hWr⟩, hlast⟩ a
          refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) a
          · simp only [r_pre, C_pre, Fin.append_left]
            exact Fin.lastCases hlast hUj i
          · simpa [r_pre, C_pre, Fin.append_right] using hWr r
      rw [hpre_split, inter_comm, ← Measure.restrict_restrict (hsys.measurable_X hs₀_nn hU'),
        ← lintegral_indicator (hsys.measurable_X hs₀_nn hU')]
      have hind_eq : (fun ω ↦ (X s₀ ⁻¹' U').indicator
          (fun ω' ↦ chainLIntegral p W dt (2 ^ m) f (X s₀ ω')) ω) =
          fun ω ↦ (U'.indicator (stepOp p W h m f)) (X s₀ ω) := by
        ext ω; by_cases hm : X s₀ ω ∈ U' <;> simp [hm, stepOp, dt]
      rw [hind_eq]
      exact (ih ((stepOp_measurable hp_m W h m hf).indicator hU')).trans (hcomm j f x)

private lemma FChain_iInf_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D W U' B' : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hW : IsOpen W) (hW_cl : closure W ⊆ D)
    (hU' : MeasurableSet U') (hB' : MeasurableSet B')
    (hU'D : U' ⊆ D) (hB'D : B' ⊆ D)
    {h : ℝ} (hh : 0 < h) (j : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    ⨅ m, FChain p W U' B' h m j u ≤
      ENNReal.ofReal (iterOp (pD D) U' h j (fun z ↦ ∫ y in B', pD D h z y) u) := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hp_m := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient.measurable
  let gB' : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∫ y in B', pD D h z y
  have hgB'_m : Measurable gB' :=
    (hk.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hgB'_nn : ∀ z, 0 ≤ gB' z := fun z ↦ integral_nonneg fun y ↦ hk.nonneg hh z y
  have hgB'_le1 : ∀ z ∈ D, gB' z ≤ 1 := fun z _ ↦
    (setIntegral_mono_set (hk.integrableOn hh z) (ae_of_all _ fun y ↦ hk.nonneg hh z y)
      hB'D.eventuallySubset).trans (by simpa [survivalProb_apply] using hk.survivalProb_le_one hh z)
  induction j generalizing u with
  | zero =>
      dsimp only [FChain]
      change ⨅ m, stepOp p W h m (B'.indicator 1) u ≤ ENNReal.ofReal (gB' u)
      calc ⨅ m, stepOp p W h m (B'.indicator 1) u
          ≤ ∫⁻ y in D, ENNReal.ofReal (pD D h u y) * B'.indicator 1 y :=
            stepOp_iInf_le hsys hD hW hW_cl hh (measurable_const.indicator hB')
              (fun y ↦ by by_cases hy : y ∈ B' <;> simp [hy]) u
        _ = ∫⁻ y in B', ENNReal.ofReal (pD D h u y) := by
            have h1 : (fun y ↦ ENNReal.ofReal (pD D h u y) * B'.indicator 1 y) =
                B'.indicator (fun y ↦ ENNReal.ofReal (pD D h u y)) := by
              ext y; by_cases hy : y ∈ B' <;> simp [hy]
            rw [h1, lintegral_indicator hB', Measure.restrict_restrict hB',
              inter_eq_self_of_subset_left hB'D]
        _ = ENNReal.ofReal (∫ y in B', pD D h u y) :=
            (ofReal_integral_eq_lintegral_ofReal ((hk.integrableOn hh u).mono_set hB'D)
              (ae_of_all _ fun y ↦ hk.nonneg hh u y)).symm
  | succ j ih =>
      have hfixed : ∀ m₁ : ℕ, ⨅ m, FChain p W U' B' h m (j + 1) u ≤
          ∫⁻ y in U', ENNReal.ofReal (pD D h u y) * FChain p W U' B' h m₁ j y :=
        fun m₁ ↦ by
        have hstep1 : ∀ m₂ : ℕ, ⨅ m, FChain p W U' B' h m (j + 1) u ≤
            stepOp p W h m₂ (U'.indicator (FChain p W U' B' h m₁ j)) u := fun m₂ ↦ by
          calc ⨅ m, FChain p W U' B' h m (j + 1) u
              ≤ FChain p W U' B' h (max m₁ m₂) (j + 1) u := iInf_le _ (max m₁ m₂)
            _ = stepOp p W h (max m₁ m₂)
                  (U'.indicator (FChain p W U' B' h (max m₁ m₂) j)) u :=
                rfl
            _ ≤ stepOp p W h (max m₁ m₂) (U'.indicator (FChain p W U' B' h m₁ j)) u :=
                stepOp_mono_fun p W h (max m₁ m₂) (fun y ↦ by
                  by_cases hy : y ∈ U'
                  · simp only [Set.indicator_of_mem hy]
                    exact FChain_antitone_level hsys hW.measurableSet hU' hB' hh j y
                      (le_max_left _ _)
                  · simp only [Set.indicator_of_notMem hy, le_rfl])
                  u
            _ ≤ stepOp p W h m₂ (U'.indicator (FChain p W U' B' h m₁ j)) u :=
                stepOp_antitone_level hsys hW.measurableSet hh
                  ((FChain_measurable hp_m hU' hB' h m₁ j).indicator hU') u (le_max_right _ _)
        calc ⨅ m, FChain p W U' B' h m (j + 1) u
            ≤ ⨅ m₂, stepOp p W h m₂ (U'.indicator (FChain p W U' B' h m₁ j)) u :=
              le_iInf hstep1
          _ ≤ ∫⁻ y in D, ENNReal.ofReal (pD D h u y) *
                U'.indicator (FChain p W U' B' h m₁ j) y :=
              stepOp_iInf_le hsys hD hW hW_cl hh
                ((FChain_measurable hp_m hU' hB' h m₁ j).indicator hU')
                (fun y ↦ by
                  by_cases hy : y ∈ U' <;>
                    simp [hy, FChain_le_one hsys hW.measurableSet hU' hB' hh m₁ j y]) u
          _ = ∫⁻ y in U', ENNReal.ofReal (pD D h u y) * FChain p W U' B' h m₁ j y := by
              have h1 : (fun y ↦ ENNReal.ofReal (pD D h u y) *
                  U'.indicator (FChain p W U' B' h m₁ j) y) =
                  U'.indicator (fun y ↦ ENNReal.ofReal (pD D h u y) *
                    FChain p W U' B' h m₁ j y) := by
                ext y; by_cases hy : y ∈ U' <;> simp [hy]
              rw [h1, lintegral_indicator hU', Measure.restrict_restrict hU',
                inter_eq_self_of_subset_left hU'D]
      have hker_m : Measurable (fun y ↦ ENNReal.ofReal (pD D h u y)) :=
        (hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          |>.ennreal_ofReal
      have hfn_m : ∀ m₁, Measurable (fun y ↦ ENNReal.ofReal (pD D h u y) *
          FChain p W U' B' h m₁ j y) := fun m₁ ↦
        hker_m.mul (FChain_measurable hp_m hU' hB' h m₁ j)
      have hfn_anti : Antitone (fun m₁ y ↦ ENNReal.ofReal (pD D h u y) *
          FChain p W U' B' h m₁ j y) := fun m₁ m₂ hm y ↦
        mul_le_mul' le_rfl (FChain_antitone_level hsys hW.measurableSet hU' hB' hh j y hm)
      have hfin0 :
          ∫⁻ y in U', ENNReal.ofReal (pD D h u y) * FChain p W U' B' h 0 j y ≠ ⊤ := by
        have hle1 :
            ∫⁻ y in U', ENNReal.ofReal (pD D h u y) * FChain p W U' B' h 0 j y ≤ 1 := by
          calc ∫⁻ y in U', ENNReal.ofReal (pD D h u y) * FChain p W U' B' h 0 j y
              ≤ ∫⁻ y in U', ENNReal.ofReal (pD D h u y) * 1 :=
                lintegral_mono fun y ↦ mul_le_mul' le_rfl
                  (FChain_le_one hsys hW.measurableSet hU' hB' hh 0 j y)
            _ = ∫⁻ y in U', ENNReal.ofReal (pD D h u y) := by simp_rw [mul_one]
            _ ≤ ∫⁻ y in D, ENNReal.ofReal (pD D h u y) := lintegral_mono_set hU'D
            _ = ENNReal.ofReal (survivalProb (pD D) D h u volume) := by
                rw [survivalProb_apply, ofReal_integral_eq_lintegral_ofReal (hk.integrableOn hh u)
                  (ae_of_all _ fun y ↦ hk.nonneg hh u y)]
            _ ≤ 1 := ENNReal.ofReal_le_one.mpr (hk.survivalProb_le_one hh u)
        exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
      calc ⨅ m, FChain p W U' B' h m (j + 1) u
          ≤ ⨅ m₁, ∫⁻ y in U', ENNReal.ofReal (pD D h u y) * FChain p W U' B' h m₁ j y :=
            le_iInf hfixed
        _ = ∫⁻ y in U', ⨅ m₁, ENNReal.ofReal (pD D h u y) * FChain p W U' B' h m₁ j y :=
            (lintegral_iInf hfn_m hfn_anti hfin0).symm
        _ = ∫⁻ y in U',
              ENNReal.ofReal (pD D h u y) * ⨅ m₁, FChain p W U' B' h m₁ j y := by
            refine lintegral_congr fun y ↦ ?_
            by_cases h0 : ENNReal.ofReal (pD D h u y) = 0
            · simp [h0]
            · exact (ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ y in U', ENNReal.ofReal (pD D h u y) *
              ENNReal.ofReal (iterOp (pD D) U' h j gB' y) :=
            lintegral_mono fun y ↦ mul_le_mul' le_rfl (ih y)
        _ = ENNReal.ofReal (iterOp (pD D) U' h (j + 1) gB' u) := by
            change _ = ENNReal.ofReal (∫ y in U', pD D h u y * iterOp (pD D) U' h j gB' y)
            rw [ofReal_integral_eq_lintegral_ofReal
              (iterOp_integrableOn hk hU' hU'D hh j hgB'_m hgB'_nn zero_le_one hgB'_le1 u)
              (ae_of_all _ fun y ↦ mul_nonneg (hk.nonneg hh u y)
                (iterOp_nonneg (hk.nonneg hh) U' j hgB'_nn y))]
            refine lintegral_congr fun y ↦ (ENNReal.ofReal_mul (hk.nonneg hh u y)).symm

private lemma survivalProb_le_punctured_add_groundState
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball3 : closedBall x₀ (3 * r) ⊆ D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig m_B' : ℝ}
    (heig_pos : 0 < eig) (hmB'_pos : 0 < m_B')
    (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ M > 0, ∀ x ∈ D, φ x ≤ M)
    (hφ_lb' : ∀ y ∈ ball x₀ (2 * r), m_B' ≤ φ y)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D, ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x)
    {s : ℝ} (hs : 0 < s) {x : EuclideanSpace ℝ (Fin d)} (hxU' : x ∈ D \ ball x₀ (2 * r)) :
    survivalProb (pD D) D s x volume ≤
      survivalProb (pD (D \ closedBall x₀ r)) (D \ closedBall x₀ r) s x volume +
        m_B'⁻¹ * φ x := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := closedBall x₀ r
  let B' : Set (EuclideanSpace ℝ (Fin d)) := ball x₀ (2 * r)
  let U : Set (EuclideanSpace ℝ (Fin d)) := D \ B
  let U' : Set (EuclideanSpace ℝ (Fin d)) := D \ B'
  have hB_sub_B' : B ⊆ B' := closedBall_subset_ball (by linarith)
  have hB'_open : IsOpen B' := isOpen_ball
  have hB'_meas : MeasurableSet B' := hB'_open.measurableSet
  have hB'_sub_D : B' ⊆ D := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))).trans hball3
  have hU_open : IsOpen U := hD_open.sdiff isClosed_closedBall
  have hU'_meas : MeasurableSet U' := hD_open.measurableSet.diff hB'_meas
  have hU'_sub_D : U' ⊆ D := sdiff_subset
  have hW_bound : ∀ {W : Set (EuclideanSpace ℝ (Fin d))}, IsOpen W → closure W ⊆ D →
      survivalProb (pD W) W s x volume ≤
        survivalProb (pD U) U s x volume + m_B'⁻¹ * φ x := by
    intro W hW_open hW_cl
    have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
    have hW_sub_D : W ⊆ D := subset_closure.trans hW_cl
    let C' : ℕ → Set Ω := fun n ↦
      {ω | ENNReal.ofReal s < exitTime W ω ∧
        ∃ k : Fin (2 ^ n), X (((k.1 + 1 : ℕ) : ℝ) * (s / (2 : ℝ) ^ n)) ω ∈ B'}
    have hC'_mono : Monotone C' := monotone_nat_of_le_succ fun n ω hω ↦ by
      refine ⟨hω.1, ?_⟩
      obtain ⟨k, hk⟩ := hω.2
      refine ⟨⟨2 * k.1 + 1, by have := k.2; rw [pow_succ']; omega⟩, ?_⟩
      have heq : (((2 * k.1 + 1 + 1 : ℕ) : ℝ) * (s / (2 : ℝ) ^ (n + 1))) =
          ((k.1 + 1 : ℕ) : ℝ) * (s / (2 : ℝ) ^ n) := by rw [pow_succ']; push_cast; ring
      rwa [heq]
    have hC'_bound : ∀ n : ℕ, prob x (C' n) ≤ ENNReal.ofReal (m_B'⁻¹ * φ x) := by
      intro n
      let h_n : ℝ := s / (2 : ℝ) ^ n
      have hh_pos : 0 < h_n := div_pos hs (by positivity)
      let A : Fin (2 ^ n) → Set Ω := fun k ↦
        {ω | ENNReal.ofReal s < exitTime W ω ∧
          (∀ j : Fin k.1, X (((j.1 + 1 : ℕ) : ℝ) * h_n) ω ∈ U') ∧
          X (((k.1 + 1 : ℕ) : ℝ) * h_n) ω ∈ B'}
      have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ by
        have heq : A k = (exitTime W ⁻¹' Ioi (ENNReal.ofReal s)) ∩
            ((⋂ j : Fin k.1, X (((j.1 + 1 : ℕ) : ℝ) * h_n) ⁻¹' U') ∩
              (X (((k.1 + 1 : ℕ) : ℝ) * h_n) ⁻¹' B')) := by ext ω; simp [A]
        rw [heq]
        exact ((hsys.measurable_exitTime hW_open) measurableSet_Ioi).inter
          ((MeasurableSet.iInter fun j : Fin k.1 ↦
            hsys.measurable_X (by positivity) hU'_meas).inter
            (hsys.measurable_X (by positivity) hB'_meas))
      have hA_disj : Pairwise (Function.onFun Disjoint A) := fun k₁ k₂ hne ↦ by
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact (h2.2.1 ⟨k₁.1, hlt⟩).2 h1.2.2
        · exact (h1.2.1 ⟨k₂.1, hgt⟩).2 h2.2.2
      have hC'_sub_ae : ∀ᵐ ω ∂(prob x), ω ∈ C' n → ω ∈ ⋃ k : Fin (2 ^ n), A k := by
        filter_upwards [hsys.ae_exitTime_eq_sInf hW_open x] with ω hτ ⟨hτW, k, hk⟩
        obtain ⟨k₀, hk₀_min, hk₀_mem⟩ := exists_least_fin
          (P := fun j : Fin (2 ^ n) ↦ X (((j.1 + 1 : ℕ) : ℝ) * h_n) ω ∈ B') ⟨k, hk⟩
        refine mem_iUnion.mpr ⟨k₀, hτW, fun j ↦ ⟨?_, hk₀_min j⟩, hk₀_mem⟩
        have hj_le : ((j.1 + 1 : ℕ) : ℝ) * h_n ≤ s := by
          have hj_lt : j.1 + 1 ≤ 2 ^ n := by omega
          calc ((j.1 + 1 : ℕ) : ℝ) * h_n ≤ (2 : ℝ) ^ n * h_n :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt) hh_pos.le
            _ = s := by dsimp only [h_n]; field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]
        refine hW_sub_D ?_
        by_contra hnotW
        have hle : exitTime W ω ≤ ENNReal.ofReal (((j.1 + 1 : ℕ) : ℝ) * h_n) := by
          rw [hτ]; exact sInf_le ⟨((j.1 + 1 : ℕ) : ℝ) * h_n, by positivity, rfl, hnotW⟩
        exact not_le_of_gt hτW (hle.trans (ENNReal.ofReal_le_ofReal hj_le))
      have hA_le : ∀ k : Fin (2 ^ n),
          prob x (A k) ≤ ENNReal.ofReal
            (iterOp (pD D) U' h_n k.1 (fun z ↦ ∫ y in B', pD D h_n z y) x) := by
        intro k
        have hstep_m : ∀ m : ℕ, prob x (A k) ≤ FChain p W U' B' h_n m k.1 x := by
          intro m
          let dt : ℝ := h_n / (2 : ℝ) ^ m
          have hdt_pos : 0 < dt := div_pos hh_pos (by positivity)
          let G_set : Set Ω :=
            {ω | (∀ j : Fin k.1, X (((j.1 + 1 : ℕ) : ℝ) * h_n) ω ∈ U') ∧
            ∀ r : Fin ((k.1 + 1) * 2 ^ m), X (((r.1 + 1 : ℕ) : ℝ) * dt) ω ∈ W}
          have hA_sub_G : ∀ᵐ ω ∂(prob x), ω ∈ A k →
              ω ∈ G_set ∩ (X (((k.1 + 1 : ℕ) : ℝ) * h_n) ⁻¹' B') := by
            filter_upwards [hsys.ae_exitTime_eq_sInf hW_open x] with ω hτ ⟨hτW, hU1, hB1⟩
            refine ⟨⟨hU1, fun r ↦ ?_⟩, hB1⟩
            have hr_le : ((r.1 + 1 : ℕ) : ℝ) * dt ≤ s := by
              have h1 : r.1 + 1 ≤ (k.1 + 1) * 2 ^ m := r.isLt
              have h2 : k.1 + 1 ≤ 2 ^ n := k.isLt
              calc ((r.1 + 1 : ℕ) : ℝ) * dt
                  ≤ (((k.1 + 1) * 2 ^ m : ℕ) : ℝ) * dt :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hdt_pos.le
                _ = ((k.1 + 1 : ℕ) : ℝ) * h_n := by
                    dsimp only [dt]; push_cast
                    field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]
                _ ≤ (2 : ℝ) ^ n * h_n :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hh_pos.le
                _ = s := by dsimp only [h_n]; field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]
            by_contra hnotW
            have hle : exitTime W ω ≤ ENNReal.ofReal (((r.1 + 1 : ℕ) : ℝ) * dt) := by
              rw [hτ]; exact sInf_le ⟨((r.1 + 1 : ℕ) : ℝ) * dt, by positivity, rfl, hnotW⟩
            exact not_le_of_gt hτW (hle.trans (ENNReal.ofReal_le_ofReal hr_le))
          have hmeas_G : prob x (G_set ∩ (X (((k.1 + 1 : ℕ) : ℝ) * h_n) ⁻¹' B')) =
              FChain p W U' B' h_n m k.1 x := by
            have hlhs : prob x (G_set ∩ (X (((k.1 + 1 : ℕ) : ℝ) * h_n) ⁻¹' B')) =
                ∫⁻ ω in G_set,
                  B'.indicator 1 (X (((k.1 + 1 : ℕ) : ℝ) * h_n) ω) ∂(prob x) := by
              have hfn : (fun ω ↦ B'.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
                  (X (((k.1 + 1 : ℕ) : ℝ) * h_n) ω)) =
                  (X (((k.1 + 1 : ℕ) : ℝ) * h_n) ⁻¹' B').indicator 1 := by
                ext ω; by_cases hm : X (((k.1 + 1 : ℕ) : ℝ) * h_n) ω ∈ B'
                · simp only [Set.indicator_of_mem hm, Set.indicator_of_mem (mem_preimage.mpr hm),
                    Pi.one_apply]
                · simp only [Set.indicator_of_notMem hm,
                    Set.indicator_of_notMem (show ω ∉ X (((k.1 + 1 : ℕ) : ℝ) * h_n) ⁻¹' B' from hm)]
              have hX_meas : MeasurableSet (X (((k.1 + 1 : ℕ) : ℝ) * h_n) ⁻¹' B') :=
                hsys.measurable_X (by positivity) hB'_meas
              rw [hfn, lintegral_indicator hX_meas]
              simp only [Pi.one_apply, setLIntegral_one, Measure.restrict_apply hX_meas, inter_comm]
            rw [hlhs]
            have hmb := markov_block_lintegral hsys hW_open.measurableSet hU'_meas hh_pos m k.1
              (f := B'.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞))
              (measurable_const.indicator hB'_meas) x
            rw [hmb]
            have hrec : ∀ j (u : EuclideanSpace ℝ (Fin d)),
                Nat.rec (stepOp p W h_n m)
                  (fun _ prev g u' ↦ stepOp p W h_n m (U'.indicator (prev g)) u') j
                  (B'.indicator 1) u = FChain p W U' B' h_n m j u := by
              intro j
              induction j with
              | zero => intro u; rfl
              | succ j ihj =>
                  intro u; dsimp only [FChain]
                  have heq : U'.indicator (Nat.rec (stepOp p W h_n m)
                      (fun _ prev g u' ↦ stepOp p W h_n m (U'.indicator (prev g)) u') j
                      (B'.indicator 1)) = U'.indicator (FChain p W U' B' h_n m j) := by
                    ext y; by_cases hy : y ∈ U' <;> simp [hy, ihj y]
                  rw [heq]
            exact hrec k.1 x
          exact (measure_mono_ae hA_sub_G).trans_eq hmeas_G
        exact (le_iInf hstep_m).trans
          (FChain_iInf_le hsys hD_open hW_open hW_cl hU'_meas hB'_meas hU'_sub_D hB'_sub_D hh_pos
            k.1 x)
      have hkD := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
      calc prob x (C' n)
          ≤ prob x (⋃ k : Fin (2 ^ n), A k) := measure_mono_ae hC'_sub_ae
        _ = ∑ k : Fin (2 ^ n), prob x (A k) := by
            rw [measure_iUnion hA_disj hA_meas, tsum_fintype]
        _ ≤ ∑ k : Fin (2 ^ n), ENNReal.ofReal
              (iterOp (pD D) U' h_n k.1 (fun z ↦ ∫ y in B', pD D h_n z y) x) :=
            Finset.sum_le_sum fun k _ ↦ hA_le k
        _ = ENNReal.ofReal (∑ k ∈ Finset.range (2 ^ n),
              iterOp (pD D) U' h_n k (fun z ↦ ∫ y in B', pD D h_n z y) x) := by
            rw [Fin.sum_univ_eq_sum_range (fun k ↦ ENNReal.ofReal
              (iterOp (pD D) U' h_n k (fun z ↦ ∫ y in B', pD D h_n z y) x)),
              ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ iterOp_nonneg (hkD.nonneg hh_pos) U' k
              (fun z ↦ integral_nonneg fun y ↦ hkD.nonneg hh_pos z y) x)]
        _ ≤ ENNReal.ofReal (m_B'⁻¹ * φ x) :=
            ENNReal.ofReal_le_ofReal (iterOp_sum_le_groundState hsys hD_open hU'_meas hB'_meas
              hU'_sub_D hB'_sub_D disjoint_sdiff_self_left heig_pos hmB'_pos hφ_meas hφ_nn hφ_bdd
              hφ_lb' hφ_eigt hh_pos (2 ^ n) x hxU'.1)
    have hcov_ae : ∀ᵐ ω ∂(prob x),
        (ENNReal.ofReal s < exitTime W ω ∧ exitTime U ω ≤ ENNReal.ofReal s) →
        ω ∈ ⋃ n, C' n := by
      filter_upwards [hsys.ae_start_rightCont x, hsys.ae_exitTime_eq_sInf hW_open x,
        hsys.ae_exitTime_eq_sInf hU_open x] with ω ⟨_, hrc⟩ hτW hτU ⟨hW_gt, hU_le⟩
      have hstayW : ∀ u ∈ Icc (0 : ℝ) s, X u ω ∈ W := fun u hu ↦ by
        by_contra hnot
        have hle : exitTime W ω ≤ ENNReal.ofReal u := by
          rw [hτW]; exact sInf_le ⟨u, hu.1, rfl, hnot⟩
        exact not_le_of_gt hW_gt (hle.trans (ENNReal.ofReal_le_ofReal hu.2))
      by_cases hXsB' : X s ω ∈ B'
      · refine mem_iUnion.mpr ⟨0, hW_gt, ⟨0, by norm_num⟩, ?_⟩
        simpa using hXsB'
      · have hXsU : X s ω ∈ U := ⟨hW_sub_D (hstayW s ⟨hs.le, le_rfl⟩),
          fun hB ↦ hXsB' (hB_sub_B' hB)⟩
        have hex_u : ∃ u ∈ Ico (0 : ℝ) s, X u ω ∉ U := by
          by_contra hall; push Not at hall
          obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp hU_open (X s ω) hXsU
          obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
            Metric.continuousWithinAt_iff.mp (hrc s hs.le) δ₁ hδ₁_pos
          have hstayU : ∀ v ∈ Ico (0 : ℝ) (s + δ₂), X v ω ∈ U := fun v hv ↦ by
            rcases lt_or_ge v s with hlt | hge
            · exact hall v ⟨hv.1, hlt⟩
            · exact hδ₁ (hδ₂ hge
                (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hv.2]))
          have hge_inf : ENNReal.ofReal (s + δ₂) ≤ exitTime U ω := by
            rw [hτU]; refine le_sInf ?_
            rintro q ⟨v, hv0, rfl, hnot⟩
            refine ENNReal.ofReal_le_ofReal ?_
            by_contra hlt; push Not at hlt
            exact hnot (hstayU v ⟨hv0, hlt⟩)
          exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
            (hge_inf.trans hU_le)
        obtain ⟨u, ⟨hu0, hus⟩, hu_notU⟩ := hex_u
        have hXuB' : X u ω ∈ B' := by
          have hXuD : X u ω ∈ D := hW_sub_D (hstayW u ⟨hu0, hus.le⟩)
          have hXuB : X u ω ∈ B := by
            by_contra hnotB; exact hu_notU ⟨hXuD, hnotB⟩
          exact hB_sub_B' hXuB
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp hB'_open (X u ω) hXuB'
        obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
          Metric.continuousWithinAt_iff.mp (hrc u hu0) δ₁ hδ₁_pos
        obtain ⟨n, hn⟩ := exists_nat_gt (s / min δ₂ (s - u))
        have h2n : s / min δ₂ (s - u) < (2 : ℝ) ^ n := by
          have : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
          linarith
        let dt : ℝ := s / (2 : ℝ) ^ n
        have hdt_pos : 0 < dt := div_pos hs (by positivity)
        have hdt_lt : dt < min δ₂ (s - u) := by
          dsimp only [dt]
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ (lt_min hδ₂_pos (sub_pos.mpr hus))] at h2n
          linarith
        let k : ℕ := Nat.floor (u / dt)
        have hk_le : (k : ℝ) * dt ≤ u :=
          (le_div_iff₀ hdt_pos).mp (Nat.floor_le (div_nonneg hu0 hdt_pos.le))
        have hu_lt : u < ((k + 1 : ℕ) : ℝ) * dt := by
          have := (div_lt_iff₀ hdt_pos).mp (Nat.lt_floor_add_one (u / dt))
          push_cast; linarith
        have hv_lt : ((k + 1 : ℕ) : ℝ) * dt < s := by
          have : ((k + 1 : ℕ) : ℝ) * dt = (k : ℝ) * dt + dt := by push_cast; ring
          linarith [hdt_lt.trans_le (min_le_right _ _)]
        have hk_lt : k < 2 ^ n := by
          have h1 : ((k + 1 : ℕ) : ℝ) * dt < (2 : ℝ) ^ n * dt := by
            simpa [dt, mul_div_cancel₀ s (by positivity : (2 : ℝ) ^ n ≠ 0)] using hv_lt
          have h2 : ((k + 1 : ℕ) : ℝ) < (2 : ℝ) ^ n := (mul_lt_mul_iff_left₀ hdt_pos).mp h1
          have h3 : k + 1 < 2 ^ n := by exact_mod_cast h2
          omega
        have hdist : dist (((k + 1 : ℕ) : ℝ) * dt) u < δ₂ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          have : ((k + 1 : ℕ) : ℝ) * dt = (k : ℝ) * dt + dt := by push_cast; ring
          linarith [hdt_lt.trans_le (min_le_left _ _)]
        exact mem_iUnion.mpr ⟨n, hW_gt, ⟨k, hk_lt⟩, hδ₁ (hδ₂ hu_lt.le hdist)⟩
    have hhit_le : (prob x).real
        {ω | ENNReal.ofReal s < exitTime W ω ∧ exitTime U ω ≤ ENNReal.ofReal s} ≤
        m_B'⁻¹ * φ x := by
      have hprob_le : prob x
          {ω | ENNReal.ofReal s < exitTime W ω ∧ exitTime U ω ≤ ENNReal.ofReal s} ≤
          ENNReal.ofReal (m_B'⁻¹ * φ x) := by
        calc prob x {ω | ENNReal.ofReal s < exitTime W ω ∧ exitTime U ω ≤ ENNReal.ofReal s}
            ≤ prob x (⋃ n, C' n) := measure_mono_ae hcov_ae
          _ = ⨆ n, prob x (C' n) := hC'_mono.measure_iUnion
          _ ≤ ENNReal.ofReal (m_B'⁻¹ * φ x) := iSup_le hC'_bound
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (inv_nonneg.mpr hmB'_pos.le) (hφ_nn x))
        hprob_le
    rw [← hsys.prob_exitTime_gt_eq_survivalProb hW_open hs x,
      ← hsys.prob_exitTime_gt_eq_survivalProb hU_open hs x]
    have hsub : {ω | ENNReal.ofReal s < exitTime W ω} ⊆
        {ω | ENNReal.ofReal s < exitTime U ω} ∪
          {ω | ENNReal.ofReal s < exitTime W ω ∧ exitTime U ω ≤ ENNReal.ofReal s} :=
        fun ω hω ↦ by
      rcases lt_or_ge (ENNReal.ofReal s) (exitTime U ω) with hlt | hle
      exacts [Or.inl hlt, Or.inr ⟨hω, hle⟩]
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
  obtain ⟨W, hW, hW_union⟩ := exists_compactClosure_exhaustion hD_open
  have htend := (hsys.exhaustion_tendsto hD_open W hW hW_union hs x).1
  exact le_of_tendsto htend (Eventually.of_forall fun i ↦
    hW_bound (hW i).1 ((hW i).2.2.1.trans (hW (i + 1)).2.2.2))

/-! ### Main Theorem for $0 < \alpha < 2$ -/

/-- For every isotropic $\alpha$-stable process with $0 < \alpha < 2$ on a nonempty bounded open
set $D \subseteq \mathbb{R}^d$, the killed survival probability at every time $s > 0$ is uniformly
dominated by a constant multiple of the ground-state eigenfunction $\varphi$. -/
theorem exists_survivalProb_le_mul_groundState_of_alpha_lt_two
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (hα : α < 2) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_ne : D.Nonempty) (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig : ℝ} (heig_pos : 0 < eig)
    (hφ_meas : Measurable φ) (hφ_cont : ContinuousOn φ D)
    (hφ_pos : ∀ x ∈ D, 0 < φ x) (hφ_zero_out : ∀ x ∉ D, φ x = 0)
    (hφ_bdd : ∃ M > 0, ∀ x ∈ D, φ x ≤ M)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D,
      ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x) :
    ∀ s > 0, ∃ C > 0, ∀ x ∈ D, survivalProb (pD D) D s x volume ≤ C * φ x := by
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ by
    by_cases hx : x ∈ D
    · exact (hφ_pos x hx).le
    · rw [hφ_zero_out x hx]
  obtain ⟨x₀, hx₀⟩ := hD_ne
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hD_open x₀ hx₀
  let r : ℝ := ε / 4
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hball3 : closedBall x₀ (3 * r) ⊆ D :=
    (closedBall_subset_ball (by dsimp only [r]; linarith)).trans hε_sub
  obtain ⟨R₀, hR₀⟩ := hD_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hD_sub_R : D ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨c_jump, hcj_pos, hcj_raw⟩ := exists_stable_smallTime_lower hsys hα R hR_pos
  have hcj : ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ z ∈ D, ∀ y ∈ D, c_jump * h ≤ p h z y :=
    fun hh0 hh1 z hz y hy ↦ hcj_raw hh0 hh1 z (hD_sub_R hz) y (hD_sub_R hy)
  have hcb2_sub : closedBall x₀ (2 * r) ⊆ D :=
    (closedBall_subset_closedBall (by linarith)).trans hball3
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := (isCompact_closedBall x₀ (2 * r)).exists_isMinOn
    ⟨x₀, mem_closedBall_self (by positivity)⟩ (hφ_cont.mono hcb2_sub)
  let m₀ : ℝ := φ y₀
  have hm₀_pos : 0 < m₀ := hφ_pos y₀ (hcb2_sub hy₀_mem)
  have hφ_lb_B : ∀ y ∈ closedBall x₀ r, m₀ ≤ φ y := fun y hy ↦
    hy₀_min (closedBall_subset_closedBall (by linarith) hy)
  have hφ_lb_B' : ∀ y ∈ ball x₀ (2 * r), m₀ ≤ φ y := fun y hy ↦
    hy₀_min (ball_subset_closedBall hy)
  obtain ⟨hcB_pos, hpunct⟩ :=
    survivalProb_punctured_le_groundState hsys hα hD_open hD_bdd hr_pos hball3 heig_pos hm₀_pos
      hφ_meas hφ_nn hφ_bdd hφ_lb_B hφ_eigt hcj_pos hcj
  intro s hs
  let c_B : ℝ := c_jump * volume.real (closedBall x₀ r) / 2
  refine ⟨2 / (m₀ * c_B * s) + m₀⁻¹, by positivity, fun x hx ↦ ?_⟩
  by_cases hxB' : x ∈ ball x₀ (2 * r)
  · have hkD := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
    have h1 : survivalProb (pD D) D s x volume ≤ 1 := hkD.survivalProb_le_one hs x
    have h2 : 1 ≤ m₀⁻¹ * φ x := by
      have := mul_le_mul_of_nonneg_left (hφ_lb_B' x hxB') (inv_nonneg.mpr hm₀_pos.le)
      rwa [inv_mul_cancel₀ hm₀_pos.ne'] at this
    have h3 : 0 ≤ (2 / (m₀ * c_B * s)) * φ x := mul_nonneg (by positivity) (hφ_pos x hx).le
    linarith
  · have hxU' : x ∈ D \ ball x₀ (2 * r) := ⟨hx, hxB'⟩
    have hxU : x ∈ D \ closedBall x₀ r :=
      ⟨hx, fun hxB ↦ hxB' (closedBall_subset_ball (by linarith) hxB)⟩
    have h1 := survivalProb_le_punctured_add_groundState hsys hD_open hr_pos hball3 heig_pos
      hm₀_pos hφ_meas hφ_nn hφ_bdd hφ_lb_B' hφ_eigt hs hxU'
    have h2 := hpunct hs x hxU
    linarith

end AlphaLtTwoUltracontract

end ProbabilityTheory

