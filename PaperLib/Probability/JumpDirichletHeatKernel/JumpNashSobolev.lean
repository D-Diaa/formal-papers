module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpNashScale

import Mathlib.Analysis.MeanInequalities

/-!
# Scale-Adapted Sobolev and Parabolic Sobolev Inequalities for Jump Dirichlet Forms

Bakry–Coulhon–Ledoux–Saloff-Coste dyadic layer-cake Sobolev inequalities and time-integrated
parabolic Sobolev inequalities for admissible Euclidean pure-jump Dirichlet forms
`IsAdmissibleJumpKernel β α ψ κ`.

## Main declarations

* `ProbabilityTheory.exists_ball_sobolev`: scale-invariant local ball Sobolev inequality with
  $\sigma =
    d / (d - \alpha / 2) > 1$ for bounded measurable functions vanishing outside $B(x_0, r)$.
* `ProbabilityTheory.exists_parabolic_sobolev`: time-integrated parabolic Sobolev inequality with
  $\theta = 1 + \alpha / (2 d) > 1$ on $[a, b] \times B(x_0, r)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

section SobolevHelpers

/-- Finite-sum $\ell^1 \hookrightarrow \ell^\sigma$ inequality for $\sigma \ge 1$. -/
private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} {σ : ℝ}
    (hσ : 1 ≤ σ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ σ ≤ (∑ i ∈ s, f i) ^ σ := by
  let S : ℝ := ∑ i ∈ s, f i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hf
  by_cases hS0 : S = 0
  · have hfi : ∀ i ∈ s, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS0
    rw [show ∑ i ∈ s, f i = 0 from hS0, Real.zero_rpow (by linarith)]
    exact (Finset.sum_eq_zero fun i hi ↦ by rw [hfi i hi, Real.zero_rpow (by linarith)]).le
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  have hnorm : ∑ i ∈ s, (f i / S) ^ σ ≤ 1 := by
    calc ∑ i ∈ s, (f i / S) ^ σ
        ≤ ∑ i ∈ s, (f i / S) := Finset.sum_le_sum fun i hi ↦ by
          have hle1 : f i / S ≤ 1 := (div_le_one hS_pos).mpr (Finset.single_le_sum hf hi)
          have hnn : 0 ≤ f i / S := div_nonneg (hf i hi) hS_pos.le
          by_cases h0 : f i / S = 0
          · rw [h0, Real.zero_rpow (by linarith)]
          · simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hnn (Ne.symm h0)) hle1 hσ
      _ = (∑ i ∈ s, f i) / S := (Finset.sum_div s f S).symm
      _ = 1 := div_self hS_pos.ne'
  have hmul := mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg hS_pos.le σ)
  rw [one_mul, Finset.sum_mul] at hmul
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).le.trans hmul
  rw [Real.div_rpow (hf i hi) hS_pos.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS_pos σ).ne']

/-- Dyadic layer function $L_k(a) = \min(a, 2^{k+1}) - \min(a, 2^k)$ for $k \in \mathbb{Z}$. -/
private noncomputable def dyadicLayer (k : ℤ) (a : ℝ) : ℝ :=
  min a ((2 : ℝ) ^ (k + 1)) - min a ((2 : ℝ) ^ k)

private lemma dyadicLayer_nonneg (k : ℤ) (a : ℝ) : 0 ≤ dyadicLayer k a := by
  dsimp only [dyadicLayer]
  exact sub_nonneg.mpr (min_le_min_left a (zpow_le_zpow_right₀ (by norm_num) (by omega)))

private lemma dyadicLayer_le (k : ℤ) (a : ℝ) : dyadicLayer k a ≤ (2 : ℝ) ^ k := by
  dsimp only [dyadicLayer]
  have h2 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k + (2 : ℝ) ^ k := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  rcases le_total a ((2 : ℝ) ^ k) with h1 | h1
  · rw [min_eq_left h1, min_eq_left (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k])]
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]
  · rw [min_eq_right h1]; linarith [min_le_right a ((2 : ℝ) ^ (k + 1))]

private lemma dyadicLayer_eq_zero_of_le (k : ℤ) {a : ℝ} (ha : a ≤ (2 : ℝ) ^ k) :
    dyadicLayer k a = 0 := by
  dsimp only [dyadicLayer]
  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [min_eq_left ha, min_eq_left (ha.trans hpow), sub_self]

private lemma dyadicLayer_eq_pow_of_ge (k : ℤ) {a : ℝ} (ha : (2 : ℝ) ^ (k + 1) ≤ a) :
    dyadicLayer k a = (2 : ℝ) ^ k := by
  dsimp only [dyadicLayer]
  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [min_eq_right ha, min_eq_right (hpow.trans ha), zpow_add_one₀ (by norm_num)]; ring

private lemma dyadicLayer_mono (k : ℤ) {a b : ℝ} (hab : a ≤ b) :
    dyadicLayer k a ≤ dyadicLayer k b := by
  dsimp only [dyadicLayer]
  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  rcases le_total a ((2 : ℝ) ^ k) with ha1 | ha1
  · rw [min_eq_left ha1, min_eq_left (ha1.trans hpow), sub_self]
    exact sub_nonneg.mpr (min_le_min_left b hpow)
  · rcases le_total b ((2 : ℝ) ^ (k + 1)) with hb2 | hb2
    · rw [min_eq_right ha1, min_eq_left (hab.trans hb2), min_eq_left hb2,
        min_eq_right (ha1.trans hab)]; linarith
    · rw [min_eq_right ha1, min_eq_right hb2, min_eq_right (hpow.trans hb2)]
      linarith [min_le_right a ((2 : ℝ) ^ (k + 1))]

private lemma sum_Ico_int_add_one {M : Type*} [AddCommMonoid M] (f : ℤ → M) {a b : ℤ}
    (hab : a ≤ b) : ∑ k ∈ Finset.Ico a (b + 1), f k = (∑ k ∈ Finset.Ico a b, f k) + f b := by
  have heq : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [heq, Finset.sum_insert (by simp), add_comm]

private lemma sum_Ico_int_eq_add_succ {M : Type*} [AddCommMonoid M] (f : ℤ → M) {a b : ℤ}
    (hab : a < b) : ∑ k ∈ Finset.Ico a b, f k = f a + ∑ k ∈ Finset.Ico (a + 1) b, f k := by
  have heq : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [heq, Finset.sum_insert (by simp)]

private lemma sum_dyadicLayer_eq (Kmin Kmax : ℤ) (hK : Kmin ≤ Kmax) (a : ℝ) :
    ∑ k ∈ Finset.Ico Kmin Kmax, dyadicLayer k a =
      min a ((2 : ℝ) ^ Kmax) - min a ((2 : ℝ) ^ Kmin) := by
  obtain ⟨n, rfl⟩ := Int.exists_add_of_le hK
  induction n with
  | zero => simp
  | succ m ih =>
    have hsub : Kmin + ↑(m + 1) = (Kmin + ↑m) + 1 := by omega
    rw [hsub, sum_Ico_int_add_one _ (by omega), ih (by omega)]
    dsimp only [dyadicLayer]; ring

private lemma sum_sq_dyadicLayer_sub_le (Kmin Kmax : ℤ) (hK : Kmin ≤ Kmax) (a b : ℝ) :
    ∑ k ∈ Finset.Ico Kmin Kmax, (dyadicLayer k a - dyadicLayer k b) ^ 2 ≤ (a - b) ^ 2 := by
  wlog hab : b ≤ a generalizing a b
  · have h := this b a (le_of_not_ge hab)
    simpa only [show ∀ k, (dyadicLayer k b - dyadicLayer k a) ^ 2 =
      (dyadicLayer k a - dyadicLayer k b) ^ 2 from fun _ ↦ by ring,
      show (b - a) ^ 2 = (a - b) ^ 2 by ring] using h
  have hnn : ∀ k ∈ Finset.Ico Kmin Kmax, 0 ≤ dyadicLayer k a - dyadicLayer k b :=
    fun k _ ↦ sub_nonneg.mpr (dyadicLayer_mono k hab)
  have hsum_sq : ∑ k ∈ Finset.Ico Kmin Kmax, (dyadicLayer k a - dyadicLayer k b) ^ 2 ≤
      (∑ k ∈ Finset.Ico Kmin Kmax, (dyadicLayer k a - dyadicLayer k b)) ^ 2 := by
    have := sum_rpow_le_rpow_sum (Finset.Ico Kmin Kmax) (σ := 2) (by norm_num) hnn
    simpa only [Real.rpow_two] using this
  have hsum_le : ∑ k ∈ Finset.Ico Kmin Kmax, (dyadicLayer k a - dyadicLayer k b) ≤ a - b := by
    rw [Finset.sum_sub_distrib, sum_dyadicLayer_eq Kmin Kmax hK a,
      sum_dyadicLayer_eq Kmin Kmax hK b]
    have hpow : (2 : ℝ) ^ Kmin ≤ (2 : ℝ) ^ Kmax := zpow_le_zpow_right₀ (by norm_num) hK
    rcases le_total a ((2 : ℝ) ^ Kmin) with ha1 | ha1
    · rw [min_eq_left ha1, min_eq_left (ha1.trans hpow),
        min_eq_left (hab.trans ha1), min_eq_left ((hab.trans ha1).trans hpow)]; linarith
    · rcases le_total b ((2 : ℝ) ^ Kmin) with hb1 | hb1
      · rw [min_eq_right ha1, min_eq_left hb1, min_eq_left (hb1.trans hpow)]
        linarith [min_le_left a ((2 : ℝ) ^ Kmax)]
      · rw [min_eq_right ha1, min_eq_right hb1]
        rcases le_total b ((2 : ℝ) ^ Kmax) with hb2 | hb2
        · rw [min_eq_left hb2]; linarith [min_le_left a ((2 : ℝ) ^ Kmax)]
        · rw [min_eq_right hb2, min_eq_right (hb2.trans hab)]; linarith
  exact hsum_sq.trans (pow_le_pow_left₀ (Finset.sum_nonneg hnn) hsum_le 2)

private lemma sum_sq_dyadicLayer_le (Kmin Kmax : ℤ) (hK : Kmin ≤ Kmax) {a : ℝ} (_ha : 0 ≤ a) :
    ∑ k ∈ Finset.Ico Kmin Kmax, dyadicLayer k a ^ 2 ≤ a ^ 2 := by
  have h1 := sum_sq_dyadicLayer_sub_le Kmin Kmax hK a 0
  have h0 : ∀ k, dyadicLayer k 0 = 0 := fun k ↦
    dyadicLayer_eq_zero_of_le k (zpow_pos (by norm_num : (0 : ℝ) < 2) k).le
  simpa only [h0, sub_zero] using h1

/-- Pointwise dyadic-layer Nash recurrence $X_{k+1} \le C_* Q_k + \frac{1}{2} X_k$. -/
private lemma ball_sobolev_layer_step {d : ℕ} {β : ℝ≥0∞} {α C_N : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) (hd_ge1 : (1 : ℝ) ≤ (d : ℝ)) (hC_N : 0 < C_N)
    (hNash : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ},
        w ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r)) →
        IntegrableOn (fun x ↦ w x ^ 2) (Metric.ball x₀ (2 * r)) volume →
        (∀ x, x ∉ Metric.ball x₀ r → w x = 0) →
        (∫ x in Metric.ball x₀ r, w x ^ 2) ^ (1 + (α / 2) / (d : ℝ)) ≤
          C_N * r ^ (-(α / 2)) *
            (stableLikeScale β α r *
              nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) w w +
              ∫ x in Metric.ball x₀ r, w x ^ 2) *
            (∫ x in Metric.ball x₀ r, |w x|) ^ (2 * (α / 2) / (d : ℝ)))
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable u)
    (hu_supp : ∀ x, x ∉ Metric.ball x₀ r → u x = 0)
    (k : ℤ) (hwk_dom : (fun x ↦ dyadicLayer k (u x)) ∈
      nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r))) :
    let δ : ℝ := α / 2
    let γ : ℝ := δ / (d : ℝ)
    let θ : ℝ := (1 - γ) / (1 + γ)
    let η : ℝ := 1 / (8 * (1 - θ))
    let Cstar : ℝ := 4 * θ * η ^ (-(1 - θ) / θ) * C_N
    let m : ℤ → ℝ := fun j ↦ volume.real {x ∈ Metric.ball x₀ r | (2 : ℝ) ^ j ≤ u x}
    let X_k : ℤ → ℝ := fun j ↦ ((2 : ℝ) ^ j) ^ 2 * (m j) ^ (1 - γ)
    let Q_k : ℝ := r ^ (-δ) * (stableLikeScale β α r *
      nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r))
        (fun x ↦ dyadicLayer k (u x)) (fun x ↦ dyadicLayer k (u x)) +
      ∫ x in Metric.ball x₀ r, dyadicLayer k (u x) ^ 2)
    X_k (k + 1) ≤ Cstar * Q_k + (1 / 2 : ℝ) * X_k k := by
  intro δ γ θ η Cstar m X_k Q_k
  have hα₀ := hadm.alpha_pos
  have hα₂ := hadm.alpha_lt_two
  have hδ_pos : 0 < δ := half_pos hα₀
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hγ_pos : 0 < γ := div_pos hδ_pos hd_pos
  have hγ_lt1 : γ < 1 := (div_lt_one hd_pos).mpr (by dsimp only [δ]; linarith)
  have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ_lt1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1mθ : 1 - θ = 2 * γ / (1 + γ) := by
    dsimp only [θ]; field_simp [(by linarith : 1 + γ ≠ 0)]; ring
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hsub_ball : Metric.ball x₀ r ⊆ Metric.ball x₀ (2 * r) :=
    Metric.ball_subset_ball (by linarith)
  have hB_fin : volume (Metric.ball x₀ r) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hB2_fin : volume (Metric.ball x₀ (2 * r)) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let wk : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ dyadicLayer k (u x)
  have hwk_meas : Measurable wk := hwk_dom.1
  have hwk2 : IntegrableOn (fun x ↦ wk x ^ 2) (Metric.ball x₀ (2 * r)) volume :=
    (integrableOn_const hB2_fin (C := ((2 : ℝ) ^ k) ^ 2)).mono'
      (hwk_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (dyadicLayer_nonneg k _) (dyadicLayer_le k _) 2)
  have hwk_supp : ∀ x, x ∉ Metric.ball x₀ r → wk x = 0 := fun x hx ↦ by
    dsimp only [wk]; rw [hu_supp x hx]
    exact dyadicLayer_eq_zero_of_le k (zpow_pos (by norm_num : (0 : ℝ) < 2) k).le
  have hN_k := hNash x₀ hr hwk_dom hwk2 hwk_supp
  have hset_k1 : MeasurableSet {x ∈ Metric.ball x₀ r | (2 : ℝ) ^ (k + 1) ≤ u x} :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_le measurable_const hu_meas)
  have hset_k : MeasurableSet {x ∈ Metric.ball x₀ r | (2 : ℝ) ^ k ≤ u x} :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_le measurable_const hu_meas)
  have hm_nn : ∀ j, 0 ≤ m j := fun _ ↦ measureReal_nonneg
  have hX_nn : 0 ≤ X_k k := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hm_nn k) _)
  have hL2_lo : ((2 : ℝ) ^ k) ^ 2 * m (k + 1) ≤ ∫ x in Metric.ball x₀ r, wk x ^ 2 := by
    have h1 : ∫ x in {x ∈ Metric.ball x₀ r | (2 : ℝ) ^ (k + 1) ≤ u x}, ((2 : ℝ) ^ k) ^ 2 ≤
        ∫ x in {x ∈ Metric.ball x₀ r | (2 : ℝ) ^ (k + 1) ≤ u x}, wk x ^ 2 :=
      setIntegral_mono_on
        (integrableOn_const (ne_top_of_le_ne_top hB_fin (measure_mono fun _ h ↦ h.1)))
        (hwk2.mono_set (fun _ h ↦ hsub_ball h.1)) hset_k1 fun x hx ↦ by
          rw [show wk x = (2 : ℝ) ^ k from dyadicLayer_eq_pow_of_ge k hx.2]
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1.trans (setIntegral_mono_set (hwk2.mono_set hsub_ball)
      (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ fun _ h ↦ h.1))
  have hL1_hi : ∫ x in Metric.ball x₀ r, |wk x| ≤ (2 : ℝ) ^ k * m k := by
    let S_k : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ Metric.ball x₀ r | (2 : ℝ) ^ k ≤ u x}
    have h1 : ∫ x in Metric.ball x₀ r, |wk x| ≤
        ∫ x in Metric.ball x₀ r, Set.indicator S_k (fun _ ↦ (2 : ℝ) ^ k) x := by
      refine setIntegral_mono_on
        ((integrableOn_of_sq_integrableOn hB_fin hwk_meas (hwk2.mono_set hsub_ball)).norm)
        ((integrableOn_const hB_fin).indicator hset_k) Metric.isOpen_ball.measurableSet
        fun x hx ↦ ?_
      rw [abs_of_nonneg (dyadicLayer_nonneg k _)]
      by_cases hu_ge : (2 : ℝ) ^ k ≤ u x
      · have hxS : x ∈ S_k := ⟨hx, hu_ge⟩
        rw [Set.indicator_of_mem hxS]; exact dyadicLayer_le k _
      · push Not at hu_ge
        have hxS : x ∉ S_k := fun h ↦ not_lt.mpr h.2 hu_ge
        rw [Set.indicator_of_notMem hxS]
        exact (dyadicLayer_eq_zero_of_le k hu_ge.le).le
    refine h1.trans_eq ?_
    rw [setIntegral_indicator hset_k, Set.inter_eq_right.mpr (Set.sep_subset _ _),
      setIntegral_const, smul_eq_mul, mul_comm]
  have hQ_nn : 0 ≤ Q_k := mul_nonneg (Real.rpow_nonneg hr.le _)
    (add_nonneg (mul_nonneg (stableLikeScale_nonneg β α r)
      (nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff _ _))
      (integral_nonneg fun _ ↦ sq_nonneg _))
  have h2k_pos : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hNash_m : (((2 : ℝ) ^ k) ^ 2 * m (k + 1)) ^ (1 + γ) ≤
      C_N * Q_k * ((2 : ℝ) ^ k * m k) ^ (2 * γ) := by
    have hL := Real.rpow_le_rpow (by positivity) hL2_lo (by positivity : 0 ≤ 1 + γ)
    have hR := Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hL1_hi
      (by positivity : 0 ≤ 2 * γ)
    have hQ_eq : C_N * r ^ (-δ) *
        (stableLikeScale β α r *
          nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) wk wk +
          ∫ x in Metric.ball x₀ r, wk x ^ 2) = C_N * Q_k := by
      dsimp only [Q_k, wk]; ring
    rw [show (α / 2) / (d : ℝ) = γ from rfl,
      show 2 * (α / 2) / (d : ℝ) = 2 * γ by dsimp only [γ]; ring, hQ_eq] at hN_k
    exact hL.trans (hN_k.trans (mul_le_mul_of_nonneg_left hR (by positivity)))
  have hcancel : ((2 : ℝ) ^ k) ^ 2 * (m (k + 1)) ^ (1 + γ) ≤ C_N * Q_k * (m k) ^ (2 * γ) := by
    rw [Real.mul_rpow (sq_nonneg _) (hm_nn _), Real.mul_rpow h2k_pos.le (hm_nn _),
      ← Real.rpow_two ((2 : ℝ) ^ k), ← Real.rpow_mul h2k_pos.le,
      show (2 : ℝ) * (1 + γ) = 2 + 2 * γ by ring, Real.rpow_add h2k_pos, Real.rpow_two] at hNash_m
    have hpos : 0 < ((2 : ℝ) ^ k) ^ (2 * γ) := Real.rpow_pos_of_pos h2k_pos _
    nlinarith
  have hgeom : ((2 : ℝ) ^ k) ^ 2 * (m (k + 1)) ^ (1 - γ) ≤
      (C_N * Q_k) ^ θ * (X_k k) ^ (1 - θ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hcancel hθ_pos.le
    have h2 := mul_le_mul_of_nonneg_right h1
      (Real.rpow_nonneg (sq_nonneg ((2 : ℝ) ^ k)) (1 - θ))
    have hL : (((2 : ℝ) ^ k) ^ 2 * (m (k + 1)) ^ (1 + γ)) ^ θ *
        (((2 : ℝ) ^ k) ^ 2) ^ (1 - θ) = ((2 : ℝ) ^ k) ^ 2 * (m (k + 1)) ^ (1 - γ) := by
      rw [Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_mul (hm_nn _),
        show (1 + γ) * θ = 1 - γ by dsimp only [θ]; field_simp [(by linarith : 1 + γ ≠ 0)]]
      have hpc : (((2 : ℝ) ^ k) ^ 2) ^ θ * (((2 : ℝ) ^ k) ^ 2) ^ (1 - θ) = ((2 : ℝ) ^ k) ^ 2 := by
        rw [← Real.rpow_add (sq_pos_of_pos h2k_pos), add_sub_cancel, Real.rpow_one]
      calc (((2 : ℝ) ^ k) ^ 2) ^ θ * m (k + 1) ^ (1 - γ) * (((2 : ℝ) ^ k) ^ 2) ^ (1 - θ)
          = ((((2 : ℝ) ^ k) ^ 2) ^ θ * (((2 : ℝ) ^ k) ^ 2) ^ (1 - θ)) *
              m (k + 1) ^ (1 - γ) := by ring
        _ = ((2 : ℝ) ^ k) ^ 2 * m (k + 1) ^ (1 - γ) := by rw [hpc]
    have hR : (C_N * Q_k * m k ^ (2 * γ)) ^ θ * (((2 : ℝ) ^ k) ^ 2) ^ (1 - θ) =
        (C_N * Q_k) ^ θ * (X_k k) ^ (1 - θ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (hm_nn _),
        show 2 * γ * θ = (1 - γ) * (1 - θ) by
          rw [h1mθ]; dsimp only [θ]; field_simp [(by linarith : 1 + γ ≠ 0)],
        Real.rpow_mul (hm_nn _)]
      dsimp only [X_k]
      rw [Real.mul_rpow (sq_nonneg _) (by positivity)]; ring
    rwa [hL, hR] at h2
  have hyoung : (C_N * Q_k) ^ θ * (X_k k) ^ (1 - θ) ≤
      θ * (η ^ (-(1 - θ) / θ) * (C_N * Q_k)) + (1 - θ) * (η * X_k k) := by
    have hsplit : (C_N * Q_k) ^ θ * (X_k k) ^ (1 - θ) =
        (η ^ (-(1 - θ) / θ) * (C_N * Q_k)) ^ θ * (η * X_k k) ^ (1 - θ) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hη_pos.le _) (by positivity),
        Real.mul_rpow hη_pos.le hX_nn, ← Real.rpow_mul hη_pos.le,
        show -(1 - θ) / θ * θ = -(1 - θ) by field_simp [hθ_pos.ne']]
      have hη1 : η ^ (-(1 - θ)) * η ^ (1 - θ) = 1 := by
        rw [← Real.rpow_add hη_pos, neg_add_cancel, Real.rpow_zero]
      calc (C_N * Q_k) ^ θ * X_k k ^ (1 - θ)
          = (η ^ (-(1 - θ)) * η ^ (1 - θ)) * (C_N * Q_k) ^ θ * X_k k ^ (1 - θ) := by
            rw [hη1, one_mul]
        _ = η ^ (-(1 - θ)) * (C_N * Q_k) ^ θ * (η ^ (1 - θ) * X_k k ^ (1 - θ)) := by ring
    rw [hsplit]
    exact Real.geom_mean_le_arith_mean2_weighted hθ_pos.le (by linarith)
      (by positivity) (by positivity) (add_sub_cancel _ _)
  have hX_succ : X_k (k + 1) = 4 * (((2 : ℝ) ^ k) ^ 2 * m (k + 1) ^ (1 - γ)) := by
    dsimp only [X_k]; rw [zpow_add_one₀ (by norm_num)]; ring
  have hη_eq : 4 * (1 - θ) * η = 1 / 2 := by
    dsimp only [η]; field_simp [(by linarith : 1 - θ ≠ 0)]; ring
  rw [hX_succ]
  calc 4 * (((2 : ℝ) ^ k) ^ 2 * m (k + 1) ^ (1 - γ))
      ≤ 4 * ((C_N * Q_k) ^ θ * X_k k ^ (1 - θ)) := by gcongr
    _ ≤ 4 * (θ * (η ^ (-(1 - θ) / θ) * (C_N * Q_k)) + (1 - θ) * (η * X_k k)) := by gcongr
    _ = Cstar * Q_k + (4 * (1 - θ) * η) * X_k k := by dsimp only [Cstar]; ring
    _ = Cstar * Q_k + (1 / 2 : ℝ) * X_k k := by rw [hη_eq]

/-- Finite-sum energy subadditivity for dyadic layers on $B(x_0, 2r)$. -/
private lemma ball_sobolev_sum_Q {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_nn : ∀ x, 0 ≤ u x)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r)))
    (hu2_r : IntegrableOn (fun x ↦ u x ^ 2) (Metric.ball x₀ r) volume)
    (hwk_dom : ∀ k : ℤ, (fun x ↦ dyadicLayer k (u x)) ∈
      nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r)))
    {Kmin Kmax : ℤ} (hK : Kmin ≤ Kmax) :
    ∑ k ∈ Finset.Ico Kmin Kmax,
      r ^ (-(α / 2)) * (stableLikeScale β α r *
        nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r))
          (fun x ↦ dyadicLayer k (u x)) (fun x ↦ dyadicLayer k (u x)) +
        ∫ x in Metric.ball x₀ r, dyadicLayer k (u x) ^ 2) ≤
      r ^ (-(α / 2)) * (stableLikeScale β α r *
        nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) u u +
        ∫ x in Metric.ball x₀ r, u x ^ 2) := by
  have hB_fin : volume (Metric.ball x₀ r) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.rpow_nonneg hr.le _)
  · refine mul_le_mul_of_nonneg_left ?_ (stableLikeScale_nonneg β α r)
    have hterm_eq : ∀ k, nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r))
        (fun x ↦ dyadicLayer k (u x)) (fun x ↦ dyadicLayer k (u x)) =
        ∫ q in Metric.ball x₀ (2 * r) ×ˢ Metric.ball x₀ (2 * r),
          (dyadicLayer k (u q.1) - dyadicLayer k (u q.2)) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := fun k ↦ by
      rw [nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff (hwk_dom k) (hwk_dom k)]
      simp_rw [← sq]
    simp_rw [hterm_eq]
    rw [← integral_finsetSum _ fun k _ ↦ (hwk_dom k).2,
      nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff hu_dom hu_dom]
    simp_rw [← sq]
    refine setIntegral_mono_on (integrable_finsetSum _ fun k _ ↦ (hwk_dom k).2) hu_dom.2
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet) fun q _ ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_sq_dyadicLayer_sub_le Kmin Kmax hK (u q.1) (u q.2))
      (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff q.1 q.2)
  · have hwk2_int : ∀ k, IntegrableOn (fun x ↦ dyadicLayer k (u x) ^ 2)
        (Metric.ball x₀ r) volume := fun k ↦
      (integrableOn_const hB_fin (C := ((2 : ℝ) ^ k) ^ 2)).mono'
        ((hwk_dom k).1.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (dyadicLayer_nonneg k _) (dyadicLayer_le k _) 2)
    rw [← integral_finsetSum _ fun k _ ↦ hwk2_int k]
    refine setIntegral_mono_on (integrable_finsetSum _ fun k _ ↦ hwk2_int k)
      hu2_r Metric.isOpen_ball.measurableSet fun x _ ↦
        sum_sq_dyadicLayer_le Kmin Kmax hK (hu_nn x)

/-- Pointwise dyadic-slice upper bound on $u(x)^{2 \sigma}$ over `Ico Kmin Kmax`. -/
private lemma rpow_le_dyadic_slice_sum {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {r M σ : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hσ_pos : 0 < σ)
    (hu_bd : ∀ x, 0 ≤ u x ∧ u x ≤ M) {Kmin Kmax : ℤ}
    (hM_lt : M < (2 : ℝ) ^ Kmax) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball x₀ r) :
    u x ^ (2 * σ) ≤ ((2 : ℝ) ^ Kmin) ^ (2 * σ) +
      (4 : ℝ) ^ σ * ∑ k ∈ Finset.Ico Kmin Kmax, ((2 : ℝ) ^ k) ^ (2 * σ) *
        Set.indicator {y ∈ Metric.ball x₀ r | (2 : ℝ) ^ k ≤ u y} (fun _ ↦ (1 : ℝ)) x := by
  by_cases hlt : u x < (2 : ℝ) ^ Kmin
  · have h1 : u x ^ (2 * σ) ≤ ((2 : ℝ) ^ Kmin) ^ (2 * σ) :=
      Real.rpow_le_rpow (hu_bd x).1 hlt.le (by positivity)
    have h2 : 0 ≤ (4 : ℝ) ^ σ * ∑ k ∈ Finset.Ico Kmin Kmax, ((2 : ℝ) ^ k) ^ (2 * σ) *
        Set.indicator {y ∈ Metric.ball x₀ r | (2 : ℝ) ^ k ≤ u y} (fun _ ↦ (1 : ℝ)) x :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    linarith
  · push Not at hlt
    have hux_pos : 0 < u x := lt_of_lt_of_le (zpow_pos (by norm_num) Kmin) hlt
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let k0 : ℤ := Int.floor (Real.log (u x) / Real.log 2)
    have hk0_le : (2 : ℝ) ^ k0 ≤ u x := by
      have hfl : (k0 : ℝ) * Real.log 2 ≤ Real.log (u x) :=
        (le_div_iff₀ hlog2).mp (Int.floor_le _)
      calc (2 : ℝ) ^ k0 = Real.exp ((k0 : ℝ) * Real.log 2) := by
            rw [← Real.rpow_intCast 2 k0, Real.rpow_def_of_pos (by norm_num), mul_comm]
        _ ≤ Real.exp (Real.log (u x)) := Real.exp_le_exp.mpr hfl
        _ = u x := Real.exp_log hux_pos
    have hk0_lt : u x < (2 : ℝ) ^ (k0 + 1) := by
      have hfl : Real.log (u x) < ((k0 : ℝ) + 1) * Real.log 2 :=
        (div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _)
      calc u x = Real.exp (Real.log (u x)) := (Real.exp_log hux_pos).symm
        _ < Real.exp (((k0 : ℝ) + 1) * Real.log 2) := Real.exp_lt_exp.mpr hfl
        _ = (2 : ℝ) ^ (k0 + 1) := by
            rw [← Real.rpow_intCast 2 (k0 + 1), Real.rpow_def_of_pos (by norm_num), mul_comm]
            push_cast; rfl
    have hk0_mem : k0 ∈ Finset.Ico Kmin Kmax := by
      rw [Finset.mem_Ico]
      refine ⟨?_, ?_⟩
      · by_contra h; push Not at h
        have : (2 : ℝ) ^ (k0 + 1) ≤ (2 : ℝ) ^ Kmin :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith
      · by_contra h; push Not at h
        have : (2 : ℝ) ^ Kmax ≤ (2 : ℝ) ^ k0 := zpow_le_zpow_right₀ (by norm_num) h
        have := (hu_bd x).2; linarith
    have hterm : u x ^ (2 * σ) ≤ (4 : ℝ) ^ σ * (((2 : ℝ) ^ k0) ^ (2 * σ) *
        Set.indicator {y ∈ Metric.ball x₀ r | (2 : ℝ) ^ k0 ≤ u y} (fun _ ↦ (1 : ℝ)) x) := by
      have hxS : x ∈ {y ∈ Metric.ball x₀ r | (2 : ℝ) ^ k0 ≤ u y} := ⟨hx, hk0_le⟩
      rw [Set.indicator_of_mem hxS, mul_one]
      have hpow : (4 : ℝ) ^ σ * ((2 : ℝ) ^ k0) ^ (2 * σ) = ((2 : ℝ) ^ (k0 + 1)) ^ (2 * σ) := by
        rw [zpow_add_one₀ (by norm_num),
          Real.mul_rpow (zpow_pos (by norm_num) _).le (by norm_num),
          show (2 : ℝ) ^ (2 * σ) = (4 : ℝ) ^ σ by rw [Real.rpow_mul (by norm_num)]; norm_num]
        ring
      rw [hpow]; exact Real.rpow_le_rpow (hu_bd x).1 hk0_lt.le (by positivity)
    have hsum_ge := Finset.single_le_sum (f := fun k ↦ ((2 : ℝ) ^ k) ^ (2 * σ) *
        Set.indicator {y ∈ Metric.ball x₀ r | (2 : ℝ) ^ k ≤ u y} (fun _ ↦ (1 : ℝ)) x)
      (fun k _ ↦ mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      hk0_mem
    have hpos_const : 0 ≤ ((2 : ℝ) ^ Kmin) ^ (2 * σ) := by positivity
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) σ]

/-- Finite-cutoff Sobolev integral bound over `Ico Kmin Kmax`, ready to send `Kmin → -∞`. -/
private lemma ball_sobolev_bound_Kmin {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {r M γ σ Cstar
    Q_total : ℝ} (hγ_lt1 : γ < 1) (hσ_gt1 : 1 < σ) (hσ_inv : (1 - γ) * σ = 1)
    (hCstar : 0 < Cstar)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable u)
    (hu_bd : ∀ x, 0 ≤ u x ∧ u x ≤ M) {Kmax : ℤ} (hM_lt : M < (2 : ℝ) ^ Kmax)
    {Q_k : ℤ → ℝ}
    (hstep_rec : ∀ k : ℤ,
      ((2 : ℝ) ^ (k + 1)) ^ 2 *
        (volume.real {x ∈ Metric.ball x₀ r | (2 : ℝ) ^ (k + 1) ≤ u x}) ^ (1 - γ) ≤
      Cstar * Q_k k + (1 / 2 : ℝ) *
        (((2 : ℝ) ^ k) ^ 2 *
          (volume.real {x ∈ Metric.ball x₀ r | (2 : ℝ) ^ k ≤ u x}) ^ (1 - γ)))
    (hsum_Q : ∀ Kmin : ℤ, Kmin ≤ Kmax → ∑ k ∈ Finset.Ico Kmin Kmax, Q_k k ≤ Q_total)
    {Kmin : ℤ} (hK : Kmin ≤ Kmax) :
    ∫ x in Metric.ball x₀ r, u x ^ (2 * σ) ≤
      ((2 : ℝ) ^ Kmin) ^ (2 * σ) * volume.real (Metric.ball x₀ r) +
        (4 : ℝ) ^ σ * (2 * Cstar * Q_total +
          2 * ((2 : ℝ) ^ Kmin) ^ 2 * (volume.real (Metric.ball x₀ r)) ^ (1 - γ)) ^ σ := by
  have hB_fin : volume (Metric.ball x₀ r) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let m : ℤ → ℝ := fun k ↦ volume.real {x ∈ Metric.ball x₀ r | (2 : ℝ) ^ k ≤ u x}
  let X_k : ℤ → ℝ := fun k ↦ ((2 : ℝ) ^ k) ^ 2 * (m k) ^ (1 - γ)
  have hm_nn : ∀ k, 0 ≤ m k := fun _ ↦ measureReal_nonneg
  have hX_nn : ∀ k, 0 ≤ X_k k := fun k ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hm_nn k) _)
  have hm_Kmax : m Kmax = 0 := by
    have hempty : {x ∈ Metric.ball x₀ r | (2 : ℝ) ^ Kmax ≤ u x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _; exact (hu_bd x).2.trans_lt hM_lt
    dsimp only [m]; rw [hempty, measureReal_empty]
  have hX_Kmax : X_k Kmax = 0 := by
    dsimp only [X_k]; rw [hm_Kmax, Real.zero_rpow (by linarith), mul_zero]
  have hshift : ∑ k ∈ Finset.Ico Kmin Kmax, X_k (k + 1) =
      (∑ k ∈ Finset.Ico Kmin Kmax, X_k k) - X_k Kmin := by
    have h1 : ∑ k ∈ Finset.Ico Kmin Kmax, X_k (k + 1) =
        ∑ j ∈ Finset.Ico (Kmin + 1) (Kmax + 1), X_k j := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro a _ b _ hab; omega
      · intro j hj; refine ⟨j - 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro _ _; rfl
    rw [h1]
    rcases eq_or_lt_of_le hK with rfl | hlt
    · simp [hX_Kmax]
    · rw [sum_Ico_int_add_one X_k (by omega), hX_Kmax, add_zero,
        sum_Ico_int_eq_add_succ X_k hlt]; ring
  have hsum_X : ∑ k ∈ Finset.Ico Kmin Kmax, X_k k ≤ 2 * Cstar * Q_total + 2 * X_k Kmin := by
    have h1 : ∑ k ∈ Finset.Ico Kmin Kmax, X_k (k + 1) ≤
        Cstar * ∑ k ∈ Finset.Ico Kmin Kmax, Q_k k +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico Kmin Kmax, X_k k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ hstep_rec k
    rw [hshift] at h1
    have hQ := hsum_Q Kmin hK
    nlinarith
  have hXK_le : X_k Kmin ≤
      ((2 : ℝ) ^ Kmin) ^ 2 * (volume.real (Metric.ball x₀ r)) ^ (1 - γ) := by
    dsimp only [X_k]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hm_nn _) ?_ (by linarith)) (sq_nonneg _)
    exact measureReal_mono (fun _ h ↦ h.1) hB_fin
  have hu2σ_int : IntegrableOn (fun x ↦ u x ^ (2 * σ)) (Metric.ball x₀ r) volume :=
    (integrableOn_const hB_fin (C := M ^ (2 * σ))).mono'
      (hu_meas.pow_const _).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_bd x).1 _)]
        exact Real.rpow_le_rpow (hu_bd x).1 (hu_bd x).2 (by positivity))
  have hset_meas : ∀ k : ℤ, MeasurableSet {y ∈ Metric.ball x₀ r | (2 : ℝ) ^ k ≤ u y} := fun k ↦
    Metric.isOpen_ball.measurableSet.inter (measurableSet_le measurable_const hu_meas)
  have hint_term : ∀ k : ℤ, IntegrableOn (fun x ↦ ((2 : ℝ) ^ k) ^ (2 * σ) *
      Set.indicator {y ∈ Metric.ball x₀ r | (2 : ℝ) ^ k ≤ u y} (fun _ ↦ (1 : ℝ)) x)
      (Metric.ball x₀ r) volume := fun k ↦
    ((integrableOn_const hB_fin).indicator (hset_meas k)).const_mul _
  have hint_rhs : IntegrableOn (fun x ↦ ((2 : ℝ) ^ Kmin) ^ (2 * σ) +
      (4 : ℝ) ^ σ * ∑ k ∈ Finset.Ico Kmin Kmax, ((2 : ℝ) ^ k) ^ (2 * σ) *
        Set.indicator {y ∈ Metric.ball x₀ r | (2 : ℝ) ^ k ≤ u y} (fun _ ↦ (1 : ℝ)) x)
      (Metric.ball x₀ r) volume :=
    (integrableOn_const hB_fin).add ((integrable_finsetSum _ fun k _ ↦ hint_term k).const_mul _)
  have hint_le := setIntegral_mono_on hu2σ_int hint_rhs Metric.isOpen_ball.measurableSet
    fun x hx ↦ rpow_le_dyadic_slice_sum (by linarith) hu_bd hM_lt hx
  have hrhs_eq : ∫ x in Metric.ball x₀ r, (((2 : ℝ) ^ Kmin) ^ (2 * σ) +
      (4 : ℝ) ^ σ * ∑ k ∈ Finset.Ico Kmin Kmax, ((2 : ℝ) ^ k) ^ (2 * σ) *
        Set.indicator {y ∈ Metric.ball x₀ r | (2 : ℝ) ^ k ≤ u y} (fun _ ↦ (1 : ℝ)) x) =
      ((2 : ℝ) ^ Kmin) ^ (2 * σ) * volume.real (Metric.ball x₀ r) +
        (4 : ℝ) ^ σ * ∑ k ∈ Finset.Ico Kmin Kmax, (X_k k) ^ σ := by
    rw [integral_add (integrableOn_const hB_fin)
        ((integrable_finsetSum _ fun k _ ↦ hint_term k).const_mul _),
      setIntegral_const, smul_eq_mul, mul_comm, integral_const_mul,
      integral_finsetSum _ fun k _ ↦ hint_term k]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, setIntegral_indicator (hset_meas k),
      Set.inter_eq_right.mpr (Set.sep_subset _ _), setIntegral_const, smul_eq_mul, mul_one]
    dsimp only [X_k, m]
    rw [Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_two ((2 : ℝ) ^ k),
      ← Real.rpow_mul (zpow_pos (by norm_num) _).le, ← Real.rpow_mul (hm_nn _),
      hσ_inv, Real.rpow_one]
  rw [hrhs_eq] at hint_le
  refine hint_le.trans ?_
  have hsum_rpow := sum_rpow_le_rpow_sum (Finset.Ico Kmin Kmax) hσ_gt1.le (fun k _ ↦ hX_nn k)
  have hsum_ub : ∑ k ∈ Finset.Ico Kmin Kmax, X_k k ≤
      2 * Cstar * Q_total +
        2 * ((2 : ℝ) ^ Kmin) ^ 2 * (volume.real (Metric.ball x₀ r)) ^ (1 - γ) := by
    linarith [hsum_X, mul_le_mul_of_nonneg_left hXK_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hpow_ub := Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ hX_nn k) hsum_ub
    (by linarith : 0 ≤ σ)
  gcongr; exact hsum_rpow.trans hpow_ub

/-- Passing $K_{\min} = K_{\max} - n \to -\infty$ removes the lower truncation error. -/
private lemma ball_sobolev_limit_Kmin {I V γ σ Cstar Q_total : ℝ}
    (hσ_pos : 0 < σ) (hCstar : 0 < Cstar) (hQ_nn : 0 ≤ Q_total) (Kmax : ℤ)
    (hbound : ∀ Kmin : ℤ, Kmin ≤ Kmax →
      I ≤ ((2 : ℝ) ^ Kmin) ^ (2 * σ) * V +
        (4 : ℝ) ^ σ * (2 * Cstar * Q_total + 2 * ((2 : ℝ) ^ Kmin) ^ 2 * V ^ (1 - γ)) ^ σ) :
    I ≤ (8 * Cstar * Q_total) ^ σ := by
  let F : ℕ → ℝ := fun n ↦
    ((2 : ℝ) ^ (Kmax - (n : ℤ))) ^ (2 * σ) * V +
      (4 : ℝ) ^ σ * (2 * Cstar * Q_total +
        2 * ((2 : ℝ) ^ (Kmax - (n : ℤ))) ^ 2 * V ^ (1 - γ)) ^ σ
  have hle_F : ∀ n : ℕ, I ≤ F n := fun n ↦ hbound (Kmax - (n : ℤ)) (by omega)
  have htend_pow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (Kmax - (n : ℤ))) atTop (nhds 0) := by
    have hrewrite : (fun n : ℕ ↦ (2 : ℝ) ^ (Kmax - (n : ℤ))) =
        fun n ↦ (2 : ℝ) ^ Kmax * ((1 / 2 : ℝ) ^ n) := by
      ext n
      rw [zpow_sub₀ (by norm_num), zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
    rw [hrewrite, ← mul_zero ((2 : ℝ) ^ Kmax)]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  have ht1 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (Kmax - (n : ℤ))) ^ (2 * σ) * V)
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (Kmax - (n : ℤ))) ^ (2 * σ))
        atTop (nhds ((0 : ℝ) ^ (2 * σ))) :=
      (Real.continuous_rpow_const (by positivity : 0 ≤ 2 * σ)).continuousAt.tendsto.comp htend_pow
    rw [Real.zero_rpow (by positivity)] at h1
    simpa only [zero_mul] using h1.mul_const V
  have ht2 : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ σ * (2 * Cstar * Q_total +
      2 * ((2 : ℝ) ^ (Kmax - (n : ℤ))) ^ 2 * V ^ (1 - γ)) ^ σ)
      atTop (nhds ((4 : ℝ) ^ σ * (2 * Cstar * Q_total) ^ σ)) := by
    have hsq : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (Kmax - (n : ℤ))) ^ 2) atTop (nhds 0) := by
      simpa using htend_pow.pow 2
    have hinner : Tendsto (fun n : ℕ ↦ 2 * Cstar * Q_total +
        2 * ((2 : ℝ) ^ (Kmax - (n : ℤ))) ^ 2 * V ^ (1 - γ))
        atTop (nhds (2 * Cstar * Q_total)) := by
      simpa using tendsto_const_nhds.add ((hsq.const_mul 2).mul_const _)
    exact ((Real.continuous_rpow_const hσ_pos.le).continuousAt.tendsto.comp
      hinner).const_mul ((4 : ℝ) ^ σ)
  have heq : (0 : ℝ) + (4 : ℝ) ^ σ * (2 * Cstar * Q_total) ^ σ = (8 * Cstar * Q_total) ^ σ := by
    rw [zero_add, ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; ring
  have htend_F : Tendsto F atTop (nhds ((8 * Cstar * Q_total) ^ σ)) := by
    rw [← heq]; exact ht1.add ht2
  exact ge_of_tendsto htend_F (Eventually.of_forall hle_F)

/-- Spatial $L^2$–$L^{2\sigma}$ interpolation $\fint |v|^{2(1+\gamma)} \le A_1^\gamma A_2$. -/
private lemma ball_lp_interp_bound {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {r M γ σ : ℝ}
    (hr : 0 < r) (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1) (h1mγ_σ : (1 - γ) * σ = 1)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_meas : Measurable v) (hv_bd : ∀ x, |v x| ≤ M) :
    (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, |v x| ^ (2 * (1 + γ)) ≤
      ((volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, v x ^ 2) ^ γ *
        ((volume.real (Metric.ball x₀ r))⁻¹ *
          ∫ x in Metric.ball x₀ r, |v x| ^ (2 * σ)) ^ (1 - γ) := by
  have hB_fin : volume (Metric.ball x₀ r) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hVr_pos : 0 < volume.real (Metric.ball x₀ r) := by
    rw [volume_real_ball_eq d x₀ hr]; have := volume_real_unitBall_pos d; positivity
  have hσ_pos : 0 < σ := by nlinarith
  let A₁ : ℝ := (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, v x ^ 2
  let A₂ : ℝ := ((volume.real (Metric.ball x₀ r))⁻¹ *
    ∫ x in Metric.ball x₀ r, |v x| ^ (2 * σ)) ^ (1 - γ)
  have hA₁_nn : 0 ≤ A₁ := mul_nonneg (inv_nonneg.mpr hVr_pos.le)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hA₂_nn : 0 ≤ A₂ := Real.rpow_nonneg
    (mul_nonneg (inv_nonneg.mpr hVr_pos.le) (integral_nonneg fun _ ↦ by positivity)) _
  have hv2_int : IntegrableOn (fun x ↦ v x ^ 2) (Metric.ball x₀ r) volume :=
    (integrableOn_const hB_fin (C := M ^ 2)).mono' (hv_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv_bd x) 2)
  have hv2σ_int : IntegrableOn (fun x ↦ |v x| ^ (2 * σ)) (Metric.ball x₀ r) volume :=
    (integrableOn_const hB_fin (C := M ^ (2 * σ))).mono'
      ((continuous_abs.measurable.comp hv_meas).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hv_bd x) (by positivity))
  by_cases hA10 : A₁ = 0
  · have hint_zero : ∫ x in Metric.ball x₀ r, v x ^ 2 = 0 :=
      (mul_eq_zero.mp hA10).resolve_left (inv_ne_zero hVr_pos.ne')
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hv2_int).mp hint_zero
    have h0 : ∫ x in Metric.ball x₀ r, |v x| ^ (2 * (1 + γ)) = 0 :=
      integral_eq_zero_of_ae (hae.mono fun x hx ↦ by
        have : v x = 0 := sq_eq_zero_iff.mp hx
        simp [this, Real.zero_rpow (by positivity : 2 * (1 + γ) ≠ 0)])
    rw [h0, mul_zero]; positivity
  have hA₁_pos : 0 < A₁ := lt_of_le_of_ne hA₁_nn (Ne.symm hA10)
  by_cases hA20 : A₂ = 0
  · have hint_zero : ∫ x in Metric.ball x₀ r, |v x| ^ (2 * σ) = 0 := by
      dsimp only [A₂] at hA20
      have h := (Real.rpow_eq_zero (mul_nonneg (inv_nonneg.mpr hVr_pos.le)
        (integral_nonneg fun _ ↦ by positivity)) (by linarith)).mp hA20
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hVr_pos.ne')
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hv2σ_int).mp hint_zero
    have h0 : ∫ x in Metric.ball x₀ r, |v x| ^ (2 * (1 + γ)) = 0 :=
      integral_eq_zero_of_ae (hae.mono fun x hx ↦ by
        have hv0 : |v x| = 0 := (Real.rpow_eq_zero (abs_nonneg _) (by positivity)).mp hx
        dsimp only; rw [hv0, Real.zero_rpow (by positivity)]; rfl)
    rw [h0, mul_zero]; positivity
  have hA₂_pos : 0 < A₂ := lt_of_le_of_ne hA₂_nn (Ne.symm hA20)
  have hpt_y : ∀ x, |v x| ^ (2 * (1 + γ)) ≤
      A₁ ^ γ * A₂ * (γ * (v x ^ 2 / A₁) + (1 - γ) * (|v x| ^ (2 * σ) / A₂ ^ σ)) := fun x ↦ by
    have h1 : |v x| ^ (2 * (1 + γ)) / (A₁ ^ γ * A₂) =
        (v x ^ 2 / A₁) ^ γ * (|v x| ^ (2 * σ) / A₂ ^ σ) ^ (1 - γ) := by
      rw [Real.div_rpow (sq_nonneg _) hA₁_pos.le,
        Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hA₂_pos.le,
        show 2 * σ * (1 - γ) = 2 by rw [mul_assoc, mul_comm σ, h1mγ_σ, mul_one],
        show σ * (1 - γ) = 1 by rw [mul_comm, h1mγ_σ], Real.rpow_one,
        ← sq_abs (v x), ← Real.rpow_two |v x|, ← Real.rpow_mul (abs_nonneg _),
        div_mul_div_comm, ← Real.rpow_add' (abs_nonneg _) (by positivity),
        show 2 * γ + 2 = 2 * (1 + γ) by ring]
    have hy := Real.geom_mean_le_arith_mean2_weighted hγ_pos.le (by linarith : 0 ≤ 1 - γ)
      (div_nonneg (sq_nonneg (v x)) hA₁_pos.le)
      (div_nonneg (Real.rpow_nonneg (abs_nonneg (v x)) (2 * σ)) (Real.rpow_nonneg hA₂_pos.le σ))
      (by ring : γ + (1 - γ) = 1)
    rw [← h1, div_le_iff₀ (by positivity)] at hy
    exact hy.trans_eq (mul_comm _ _)
  have hv2θ_int : IntegrableOn (fun x ↦ |v x| ^ (2 * (1 + γ))) (Metric.ball x₀ r) volume :=
    (integrableOn_const hB_fin (C := M ^ (2 * (1 + γ)))).mono'
      ((continuous_abs.measurable.comp hv_meas).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hv_bd x) (by positivity))
  have hint := setIntegral_mono_on hv2θ_int
    ((((hv2_int.div_const A₁).const_mul γ).add
      ((hv2σ_int.div_const (A₂ ^ σ)).const_mul (1 - γ))).const_mul (A₁ ^ γ * A₂))
    Metric.isOpen_ball.measurableSet fun x _ ↦ hpt_y x
  have hrhs_eval : ∫ x in Metric.ball x₀ r,
      A₁ ^ γ * A₂ * (γ * (v x ^ 2 / A₁) + (1 - γ) * (|v x| ^ (2 * σ) / A₂ ^ σ)) =
      A₁ ^ γ * A₂ * (γ * ((∫ x in Metric.ball x₀ r, v x ^ 2) / A₁) +
        (1 - γ) * ((∫ x in Metric.ball x₀ r, |v x| ^ (2 * σ)) / A₂ ^ σ)) := by
    rw [integral_const_mul, integral_add ((hv2_int.div_const A₁).const_mul γ)
        ((hv2σ_int.div_const (A₂ ^ σ)).const_mul (1 - γ)),
      integral_const_mul, integral_const_mul, integral_div, integral_div]
  dsimp only [Pi.add_apply] at hint
  rw [hrhs_eval] at hint
  refine (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hVr_pos.le)).trans_eq ?_
  have hA2_pow : A₂ ^ σ = (volume.real (Metric.ball x₀ r))⁻¹ *
      ∫ x in Metric.ball x₀ r, |v x| ^ (2 * σ) := by
    dsimp only [A₂]
    rw [← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr hVr_pos.le)
      (integral_nonneg fun _ ↦ by positivity)), h1mγ_σ, Real.rpow_one]
  have h1eq : (volume.real (Metric.ball x₀ r))⁻¹ *
      ((∫ x in Metric.ball x₀ r, v x ^ 2) / A₁) = 1 := by
    rw [← mul_div_assoc]; exact div_self hA₁_pos.ne'
  have h2eq : (volume.real (Metric.ball x₀ r))⁻¹ *
      ((∫ x in Metric.ball x₀ r, |v x| ^ (2 * σ)) / A₂ ^ σ) = 1 := by
    rw [← mul_div_assoc, ← hA2_pow]; exact div_self (Real.rpow_pos_of_pos hA₂_pos σ).ne'
  calc (volume.real (Metric.ball x₀ r))⁻¹ *
        (A₁ ^ γ * A₂ * (γ * ((∫ x in Metric.ball x₀ r, v x ^ 2) / A₁) +
          (1 - γ) * ((∫ x in Metric.ball x₀ r, |v x| ^ (2 * σ)) / A₂ ^ σ)))
      = A₁ ^ γ * A₂ * (γ * ((volume.real (Metric.ball x₀ r))⁻¹ *
            ((∫ x in Metric.ball x₀ r, v x ^ 2) / A₁)) +
          (1 - γ) * ((volume.real (Metric.ball x₀ r))⁻¹ *
            ((∫ x in Metric.ball x₀ r, |v x| ^ (2 * σ)) / A₂ ^ σ))) := by ring
    _ = A₁ ^ γ * A₂ := by rw [h1eq, h2eq]; ring

end SobolevHelpers

section SobolevInequalities

/-- **Scale-invariant local ball Sobolev inequality**: with $\delta = \alpha / 2 \in (0, 1)$
and $\sigma = d / (d - \delta) > 1$, there exists $C_S > 0$ such that for every ball
$B(x_0, r)$ ($r > 0$) and every bounded measurable $w \in \mathcal{F}(B(x_0, 2r))$ vanishing
outside $B(x_0, r)$,
$$\left(\int_{B(x_0, r)} |w|^{2 \sigma}\right)^{1 / \sigma} \le C_S\,r^{-\delta}\,
\bigl(\Phi_{\beta, \alpha}(r)\,\mathcal{E}_{B(x_0, 2r)}(w, w) + \int_{B(x_0, r)} w^2\bigr).$$ -/
theorem exists_ball_sobolev {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_S > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}, 0 ≤ M →
        w ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r)) →
        (∀ x, |w x| ≤ M) →
        (∀ x, x ∉ Metric.ball x₀ r → w x = 0) →
        (∫ x in Metric.ball x₀ r, |w x| ^ (2 * ((d : ℝ) / ((d : ℝ) - α / 2)))) ^
            (((d : ℝ) - α / 2) / (d : ℝ)) ≤
          C_S * r ^ (-(α / 2)) *
            (stableLikeScale β α r *
              nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) w w +
              ∫ x in Metric.ball x₀ r, w x ^ 2) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h ↦ by
    have := hadm.nontrivial_space; subst h
    exact not_subsingleton (EuclideanSpace ℝ (Fin 0)) inferInstance)
  have hα₀ := hadm.alpha_pos
  have hα₂ := hadm.alpha_lt_two
  let δ : ℝ := α / 2
  let γ : ℝ := δ / (d : ℝ)
  let σ : ℝ := (d : ℝ) / ((d : ℝ) - δ)
  have hδ_pos : 0 < δ := half_pos hα₀
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hdd_pos : 0 < (d : ℝ) - δ := by dsimp only [δ]; linarith
  have hγ_pos : 0 < γ := div_pos hδ_pos hd_pos
  have hγ_lt1 : γ < 1 := (div_lt_one hd_pos).mpr (by dsimp only [δ]; linarith)
  have h1mγ : 1 - γ = ((d : ℝ) - δ) / (d : ℝ) := by dsimp only [γ]; field_simp [hd_pos.ne']
  have hσ_gt1 : 1 < σ := (one_lt_div hdd_pos).mpr (by linarith)
  have hσ_inv : σ⁻¹ = 1 - γ := by
    rw [h1mγ]; dsimp only [σ]; field_simp [hd_pos.ne', hdd_pos.ne']
  have h1mγ_σ : (1 - γ) * σ = 1 := by rw [← hσ_inv, inv_mul_cancel₀ (by linarith)]
  let θ : ℝ := (1 - γ) / (1 + γ)
  have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ_lt1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨C_N, hC_N, hNash⟩ := exists_ball_nash hadm
  let η : ℝ := 1 / (8 * (1 - θ))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  let Cstar : ℝ := 4 * θ * η ^ (-(1 - θ) / θ) * C_N
  have hCstar_pos : 0 < Cstar := by positivity
  refine ⟨8 * Cstar, by positivity, fun x₀ {r} hr {w} {M} hM hw hbd hsupp ↦ ?_⟩
  have hB_fin : volume (Metric.ball x₀ r) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ |w x|
  have hu_meas : Measurable u := continuous_abs.measurable.comp hw.1
  have hu_bd : ∀ x, 0 ≤ u x ∧ u x ≤ M := fun x ↦ ⟨abs_nonneg _, hbd x⟩
  have hu_supp : ∀ x, x ∉ Metric.ball x₀ r → u x = 0 := fun x hx ↦ by simp [u, hsupp x hx]
  have hu2_r : IntegrableOn (fun x ↦ u x ^ 2) (Metric.ball x₀ r) volume :=
    (integrableOn_const hB_fin (C := M ^ 2)).mono' (hu_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2)
  have hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r)) := by
    refine ⟨hu_meas, hw.2.mono' ?_ (ae_of_all _ fun q ↦ ?_)⟩
    · exact ((((hu_meas.comp measurable_fst).sub (hu_meas.comp measurable_snd)).pow_const 2).mul
        (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff)).aestronglyMeasurable
    · have hJ := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff q.1 q.2
      simp only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ)]
      refine mul_le_mul_of_nonneg_right ?_ hJ
      rw [← sq_abs (u q.1 - u q.2), ← sq_abs (w q.1 - w q.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (w q.1) (w q.2)) 2
  have hEu_le : nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) u u ≤
      nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) w w := by
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hu_dom hu_dom,
      nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hw hw]
    refine setIntegral_mono_on (by simpa only [sq] using hu_dom.2)
      (by simpa only [sq] using hw.2)
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet) fun q _ ↦ ?_
    have hJ := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff q.1 q.2
    simp_rw [← sq]
    refine mul_le_mul_of_nonneg_right ?_ hJ
    rw [← sq_abs (u q.1 - u q.2), ← sq_abs (w q.1 - w q.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (w q.1) (w q.2)) 2
  have hwk_dom : ∀ k : ℤ, (fun x ↦ dyadicLayer k (u x)) ∈
      nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r)) := fun k ↦ by
    have hmeas : Measurable (fun x ↦ dyadicLayer k (u x)) :=
      (hu_meas.min measurable_const).sub (hu_meas.min measurable_const)
    refine ⟨hmeas, hu_dom.2.mono' ?_ (ae_of_all _ fun q ↦ ?_)⟩
    · exact ((((hmeas.comp measurable_fst).sub (hmeas.comp measurable_snd)).pow_const 2).mul
        (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff)).aestronglyMeasurable
    · have hJ := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff q.1 q.2
      simp only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ)]
      refine mul_le_mul_of_nonneg_right ?_ hJ
      have h1 := sum_sq_dyadicLayer_sub_le k (k + 1) (by omega) (u q.1) (u q.2)
      rwa [sum_Ico_int_eq_add_succ _ (by omega), Finset.Ico_self, Finset.sum_empty, add_zero] at h1
  let Q_total : ℝ := r ^ (-δ) * (stableLikeScale β α r *
    nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) w w +
    ∫ x in Metric.ball x₀ r, w x ^ 2)
  have hQ_nn : 0 ≤ Q_total := mul_nonneg (Real.rpow_nonneg hr.le _)
    (add_nonneg (mul_nonneg (stableLikeScale_nonneg β α r)
      (nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff _ _))
      (integral_nonneg fun _ ↦ sq_nonneg _))
  obtain ⟨Kmax_nat, hKmax_lt⟩ := exists_nat_gt (M + 1)
  let Kmax : ℤ := Kmax_nat
  have hM_lt : M < (2 : ℝ) ^ Kmax := by
    have h1 : (Kmax_nat : ℝ) < (2 : ℝ) ^ Kmax_nat := by
      exact_mod_cast Nat.lt_two_pow_self (n := Kmax_nat)
    dsimp only [Kmax]; rw [zpow_natCast]; linarith
  have hfinal_pow : ∫ x in Metric.ball x₀ r, u x ^ (2 * σ) ≤ (8 * Cstar * Q_total) ^ σ :=
    ball_sobolev_limit_Kmin (by linarith) hCstar_pos hQ_nn Kmax fun Kmin hK ↦
      ball_sobolev_bound_Kmin hγ_lt1 hσ_gt1 h1mγ_σ hCstar_pos hu_meas hu_bd hM_lt
        (fun k ↦ ball_sobolev_layer_step hadm hd_ge1 hC_N hNash x₀ hr hu_meas hu_supp k (hwk_dom k))
        (fun Kmin' hK' ↦ (ball_sobolev_sum_Q hadm x₀ hr (fun x ↦ (hu_bd x).1)
          hu_dom hu2_r hwk_dom hK').trans (by
            have hsc_nn := stableLikeScale_nonneg β α r
            have hsq : ∫ x in Metric.ball x₀ r, u x ^ 2 =
                ∫ x in Metric.ball x₀ r, w x ^ 2 :=
              setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ sq_abs (w x)
            dsimp only [Q_total]; rw [hsq]
            exact mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hEu_le hsc_nn) le_rfl)
              (Real.rpow_nonneg hr.le _)))
        hK
  have hrpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (hu_bd _).1 _)
    hfinal_pow (by positivity : 0 ≤ σ⁻¹)
  rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ (by linarith : σ ≠ 0), Real.rpow_one,
    hσ_inv, h1mγ] at hrpow
  simpa only [Q_total, mul_assoc] using hrpow

/-- **Scale-invariant parabolic Sobolev inequality**: with $\gamma = \alpha / (2 d) \in (0, 1)$
and $\theta = 1 + \gamma > 1$, there exists $C_{\mathrm{PS}} > 0$ such that for every time
interval $[a, b]$ ($a < b$), every ball $B(x_0, r)$ ($r > 0$), and every family
$w : \mathbb{R} \to \mathbb{R}^d \to \mathbb{R}$ vanishing outside $B(x_0, r)$ with uniform
bound $M$,
$$\int_a^b \fint_{B(x_0, r)} |w(t, x)|^{2 \theta}\,dx\,dt \le C_{\mathrm{PS}}\,
E_{\sup}^\gamma \int_a^b \left(\frac{\Phi_{\beta, \alpha}(r)}{|B(x_0, r)|}
\mathcal{E}_{B(x_0, 2r)}(w(t), w(t)) + \fint_{B(x_0, r)} w(t, x)^2\,dx\right) dt$$
whenever $\fint_{B(x_0, r)} w(t)^2 \le E_{\sup}$ for all $t \in [a, b]$. -/
theorem exists_parabolic_sobolev {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_PS > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r a b E_sup M : ℝ},
      0 < r → a < b → 0 ≤ E_sup → 0 ≤ M →
      ∀ {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ t ∈ Set.Icc a b,
          w t ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r))) →
        (∀ t ∈ Set.Icc a b, ∀ x, |w t x| ≤ M) →
        (∀ t ∈ Set.Icc a b, ∀ x, x ∉ Metric.ball x₀ r → w t x = 0) →
        (∀ t ∈ Set.Icc a b,
          (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2 ≤ E_sup) →
        IntegrableOn (fun t ↦ (volume.real (Metric.ball x₀ r))⁻¹ *
          ∫ x in Metric.ball x₀ r, |w t x| ^ (2 * (1 + (α / 2) / (d : ℝ))))
          (Set.Icc a b) volume →
        IntegrableOn (fun t ↦
          stableLikeScale β α r * (volume.real (Metric.ball x₀ r))⁻¹ *
            nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) (w t) (w t) +
          (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2)
          (Set.Icc a b) volume →
        ∫ t in Set.Icc a b, (volume.real (Metric.ball x₀ r))⁻¹ *
            ∫ x in Metric.ball x₀ r, |w t x| ^ (2 * (1 + (α / 2) / (d : ℝ))) ≤
          C_PS * E_sup ^ ((α / 2) / (d : ℝ)) *
            ∫ t in Set.Icc a b,
              (stableLikeScale β α r * (volume.real (Metric.ball x₀ r))⁻¹ *
                nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) (w t) (w t) +
              (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h ↦ by
    have := hadm.nontrivial_space; subst h
    exact not_subsingleton (EuclideanSpace ℝ (Fin 0)) inferInstance)
  have hα₀ := hadm.alpha_pos
  have hα₂ := hadm.alpha_lt_two
  let δ : ℝ := α / 2
  let γ : ℝ := δ / (d : ℝ)
  let σ : ℝ := (d : ℝ) / ((d : ℝ) - δ)
  let V₁ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁ : 0 < V₁ := volume_real_unitBall_pos d
  have hδ_pos : 0 < δ := half_pos hα₀
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hdd_pos : 0 < (d : ℝ) - δ := by dsimp only [δ]; linarith
  have hγ_pos : 0 < γ := div_pos hδ_pos hd_pos
  have hγ_lt1 : γ < 1 := (div_lt_one hd_pos).mpr (by dsimp only [δ]; linarith)
  have h1mγ : 1 - γ = ((d : ℝ) - δ) / (d : ℝ) := by dsimp only [γ]; field_simp [hd_pos.ne']
  have h1mγ_σ : (1 - γ) * σ = 1 := by
    rw [h1mγ]; dsimp only [σ]; field_simp [hd_pos.ne', hdd_pos.ne']
  obtain ⟨C_S, hC_S, hSob⟩ := exists_ball_sobolev hadm
  refine ⟨C_S * V₁ ^ γ, by positivity,
    fun x₀ {r a b E_sup M} hr _ hEsup hM {w} hw hbd hsupp hL2 hintL hintR ↦ ?_⟩
  have hVr_eq : volume.real (Metric.ball x₀ r) = r ^ d * V₁ := volume_real_ball_eq d x₀ hr
  have hVr_pos : 0 < volume.real (Metric.ball x₀ r) := by rw [hVr_eq]; positivity
  have hscale : (volume.real (Metric.ball x₀ r))⁻¹ ^ (1 - γ) * r ^ (-δ) =
      V₁ ^ γ * (volume.real (Metric.ball x₀ r))⁻¹ := by
    have hVr_rpow : (volume.real (Metric.ball x₀ r)) ^ γ = r ^ δ * V₁ ^ γ := by
      rw [hVr_eq, Real.mul_rpow (pow_nonneg hr.le _) hV₁.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hr.le, show (d : ℝ) * γ = δ by dsimp only [γ]; field_simp [hd_pos.ne']]
    rw [Real.inv_rpow hVr_pos.le, Real.rpow_sub hVr_pos, Real.rpow_one, Real.rpow_neg hr.le,
      hVr_rpow]
    field_simp [hVr_pos.ne', (Real.rpow_pos_of_pos hr δ).ne', (Real.rpow_pos_of_pos hV₁ γ).ne']
  rw [← integral_const_mul]
  refine setIntegral_mono_on hintL (hintR.const_mul _) measurableSet_Icc fun t ht ↦ ?_
  let A₁ : ℝ := (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2
  let A₂ : ℝ := ((volume.real (Metric.ball x₀ r))⁻¹ *
    ∫ x in Metric.ball x₀ r, |w t x| ^ (2 * σ)) ^ (1 - γ)
  have hA₁_nn : 0 ≤ A₁ := mul_nonneg (inv_nonneg.mpr hVr_pos.le)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hA₂_nn : 0 ≤ A₂ := Real.rpow_nonneg
    (mul_nonneg (inv_nonneg.mpr hVr_pos.le) (integral_nonneg fun _ ↦ by positivity)) _
  have hA₂_le : A₂ ≤ C_S * V₁ ^ γ *
      (stableLikeScale β α r * (volume.real (Metric.ball x₀ r))⁻¹ *
        nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) (w t) (w t) +
      (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2) := by
    have hS := hSob x₀ hr hM (hw t ht) (hbd t ht) (hsupp t ht)
    calc A₂ = (volume.real (Metric.ball x₀ r))⁻¹ ^ (1 - γ) *
            (∫ x in Metric.ball x₀ r, |w t x| ^ (2 * σ)) ^ (((d : ℝ) - δ) / (d : ℝ)) := by
          dsimp only [A₂]; rw [Real.mul_rpow (inv_nonneg.mpr hVr_pos.le)
            (integral_nonneg fun _ ↦ by positivity), h1mγ]
      _ ≤ (volume.real (Metric.ball x₀ r))⁻¹ ^ (1 - γ) *
            (C_S * r ^ (-δ) * (stableLikeScale β α r *
              nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) (w t) (w t) +
              ∫ x in Metric.ball x₀ r, w t x ^ 2)) := by gcongr
      _ = C_S * ((volume.real (Metric.ball x₀ r))⁻¹ ^ (1 - γ) * r ^ (-δ)) *
            (stableLikeScale β α r *
              nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) (w t) (w t) +
              ∫ x in Metric.ball x₀ r, w t x ^ 2) := by ring
      _ = C_S * V₁ ^ γ *
            (stableLikeScale β α r * (volume.real (Metric.ball x₀ r))⁻¹ *
              nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) (w t) (w t) +
            (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2) := by
          rw [hscale]; ring
  have hinterp := ball_lp_interp_bound (x₀ := x₀) hr hγ_pos hγ_lt1 h1mγ_σ (hw t ht).1 (hbd t ht)
  calc (volume.real (Metric.ball x₀ r))⁻¹ *
          ∫ x in Metric.ball x₀ r, |w t x| ^ (2 * (1 + γ))
      ≤ A₁ ^ γ * A₂ := hinterp
    _ ≤ E_sup ^ γ * (C_S * V₁ ^ γ *
          (stableLikeScale β α r * (volume.real (Metric.ball x₀ r))⁻¹ *
            nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) (w t) (w t) +
          (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2)) :=
        mul_le_mul (Real.rpow_le_rpow hA₁_nn (hL2 t ht) hγ_pos.le) hA₂_le hA₂_nn
          (Real.rpow_nonneg hEsup _)
    _ = C_S * V₁ ^ γ * E_sup ^ γ *
          (stableLikeScale β α r * (volume.real (Metric.ball x₀ r))⁻¹ *
            nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) (w t) (w t) +
          (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2) := by ring

end SobolevInequalities

end ProbabilityTheory
