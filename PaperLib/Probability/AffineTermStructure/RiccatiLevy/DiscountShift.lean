module

public import PaperLib.Probability.AffineTermStructure.Riccati

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Conditional Discount-Laplace Shift and Canonical Bond Martingales

This module formalizes, proving the
conditional discount-Laplace Markov shift (`IsConservativeCBIFamily.condExp_discount_shift`) and
canonical discounted bond martingale generation
(`IsConservativeCBIFamily.exists_martingale_discountedBondProcess`) for conservative CBI families.

## Main declarations

* `ProbabilityTheory.IsConservativeCBIFamily.condExp_discount_shift`,
  `ProbabilityTheory.IsConservativeCBIFamily.exists_martingale_discountedBondProcess`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma finsetProd_exp_sm_bd_int {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {m : ℕ} (t : Fin m → ℝ≥0) {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) :
    let F : Ω → ℝ := fun ω ↦ ∏ i : Fin m, Real.exp (-c i * max 0 (R (t i) ω))
    StronglyMeasurable F ∧ (∀ ω, ‖F ω‖ ≤ 1) ∧ (∀ ⦃x : ℝ⦄, 0 ≤ x → Integrable F (P x)) := by
  intro F
  have hF_sm : StronglyMeasurable F := by
    have heq : F = ∏ i : Fin m, fun ω ↦ Real.exp (-c i * max 0 (R (t i) ω)) := by
      ext ω
      simp [F]
    rw [heq]
    exact Finset.stronglyMeasurable_prod Finset.univ fun i _ ↦
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.max continuous_id))).comp_stronglyMeasurable
        ((hM.stronglyAdapted (t i)).mono (ℱ.le _))
  have hF_bd : ∀ ω, ‖F ω‖ ≤ 1 := fun ω ↦ by
    dsimp only [F]
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le)]
    exact Finset.prod_le_one₀ (fun i _ ↦ (Real.exp_pos _).le) fun i _ ↦
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hc i)) (le_max_left _ _))
  refine ⟨hF_sm, hF_bd, fun x hx ↦ ?_⟩
  let _ : IsProbabilityMeasure (P x) := hM.isProbabilityMeasure hx
  exact Integrable.of_bound hF_sm.aestronglyMeasurable 1 (ae_of_all _ hF_bd)

private lemma condExp_prod_exp_of_isConservativeCBIFamily
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hCBI : IsConservativeCBIFamily params ℱ P R) (hcons : params.IsConservative) :
    ∀ (m : ℕ) (t : Fin m → ℝ≥0), Monotone t → ∀ (c : Fin m → ℝ), (∀ i, 0 ≤ c i) →
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ s : ℝ≥0,
        (P x)[fun ω ↦ ∏ i : Fin m, Real.exp (-c i * max 0 (R (s + t i) ω)) | ℱ s]
          =ᵐ[P x] fun ω ↦ Real.exp (-A - B * max 0 (R s ω))) := by
  intro m
  induction m with
  | zero =>
    intro t _ c _
    refine ⟨0, 0, le_rfl, le_rfl, fun x hx s ↦ ?_⟩
    let _ : IsProbabilityMeasure (P x) := hCBI.markov.isProbabilityMeasure hx
    simp only [Finset.univ_eq_empty, Finset.prod_empty, neg_zero, zero_mul, sub_zero,
      Real.exp_zero]
    exact EventuallyEq.of_eq (condExp_const (ℱ.le s) (1 : ℝ))
  | succ m ih =>
    intro t ht c hc
    let t' : Fin m → ℝ≥0 := fun j ↦ t j.succ - t 0
    let c' : Fin m → ℝ := fun j ↦ c j.succ
    obtain ⟨A', B', hA', hB', ih_ce⟩ := ih t'
      (fun _ _ hij ↦ tsub_le_tsub_right (ht (Fin.le_def.mpr (Nat.succ_le_succ hij))) (t 0))
      c' fun j ↦ hc j.succ
    let c₀ : ℝ := c 0 + B'
    have hc₀ : 0 ≤ c₀ := add_nonneg (hc 0) hB'
    obtain ⟨ψ, _, hψ_ode, hψ_nn, _⟩ := exists_unique_riccati_psi params hcons hc₀
    let A : ℝ := A' + ∫ r in (0 : ℝ)..(t 0 : ℝ), params.immigrationMechanism (ψ r)
    let B : ℝ := ψ (t 0 : ℝ)
    refine ⟨A, B, add_nonneg hA' (intervalIntegral.integral_nonneg (t 0).coe_nonneg
      fun r hr ↦ params.immigrationMechanism_nonneg (hψ_nn hr.1)), hψ_nn (t 0).coe_nonneg,
      fun x hx s ↦ ?_⟩
    let _ : IsProbabilityMeasure (P x) := hCBI.markov.isProbabilityMeasure hx
    let Z : Ω → ℝ := fun ω ↦ Real.exp (-c 0 * max 0 (R (s + t 0) ω))
    let Y : Ω → ℝ := fun ω ↦ ∏ j : Fin m, Real.exp (-c' j * max 0 (R ((s + t 0) + t' j) ω))
    have hprod_eq : (fun ω ↦ ∏ i : Fin (m + 1), Real.exp (-c i * max 0 (R (s + t i) ω))) =
        Z * Y := by
      ext ω
      rw [Fin.prod_univ_succ]
      dsimp only [Z, Y, Pi.mul_apply, c', t']
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [add_assoc, add_tsub_cancel_of_le (ht (Fin.zero_le j.succ))]
    have hZ_sm : StronglyMeasurable[ℱ (s + t 0)] Z :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.max continuous_id))).comp_stronglyMeasurable
        (hCBI.markov.stronglyAdapted (s + t 0))
    obtain ⟨hY_sm, hY_bd, hY_int⟩ :=
      finsetProd_exp_sm_bd_int hCBI.markov (fun j ↦ (s + t 0) + t' j) fun j ↦ hc j.succ
    have hZY_int : Integrable (Z * Y) (P x) :=
      Integrable.of_bound ((hZ_sm.mono (ℱ.le _)).mul hY_sm).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          have hZ_le : Z ω ≤ 1 := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hc 0)) (le_max_left _ _))
          have hY_nn : 0 ≤ Y ω := Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
          have hY_le : Y ω ≤ 1 := (Real.norm_of_nonneg hY_nn).symm.trans_le (hY_bd ω)
          rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hY_nn)]
          exact (mul_le_mul_of_nonneg_right hZ_le hY_nn).trans (by linarith))
    let g : ℝ →ᵇ ℝ := ⟨⟨fun y ↦ Real.exp (-A' - c₀ * max 0 y), by fun_prop⟩, Real.exp (-A'),
      fun y₁ y₂ ↦ by
        have hbd (y : ℝ) : Real.exp (-A' - c₀ * max 0 y) ≤ Real.exp (-A') :=
          Real.exp_le_exp.mpr (by linarith [mul_nonneg hc₀ (le_max_left (0 : ℝ) y)])
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [Real.exp_pos (-A' - c₀ * max 0 y₁), hbd y₂],
          by linarith [Real.exp_pos (-A' - c₀ * max 0 y₂), hbd y₁]⟩⟩
    have hpull : (P x)[Z * Y | ℱ (s + t 0)] =ᵐ[P x] fun ω ↦ g (R (s + t 0) ω) := by
      refine (condExp_mul_of_stronglyMeasurable_left hZ_sm hZY_int (hY_int hx)).trans ?_
      filter_upwards [ih_ce hx (s + t 0)] with ω hω
      dsimp only [Pi.mul_apply, Z, g, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
      rw [hω, ← Real.exp_add]
      congr 1
      dsimp only [c₀]
      ring
    have heval : (fun ω ↦ ∫ ω', g (R (t 0) ω') ∂(P (R s ω))) =ᵐ[P x]
        fun ω ↦ Real.exp (-A - B * max 0 (R s ω)) := by
      filter_upwards [hCBI.markov.ae_nonneg hx] with ω hω
      have hy := hω s
      have hcongr_y : (fun ω' ↦ g (R (t 0) ω')) =ᵐ[P (R s ω)] fun ω' ↦ Real.exp (-A') *
          Real.exp (-(0 * ∫ r in (0 : ℝ)..(t 0 : ℝ), R r.toNNReal ω') - c₀ * R (t 0) ω') := by
        filter_upwards [hCBI.markov.ae_nonneg hy] with ω' hω'
        dsimp only [g, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
        rw [max_eq_right (hω' (t 0)), zero_mul, neg_zero, zero_sub, ← Real.exp_add]
        ring_nf
      rw [integral_congr_ae hcongr_y, integral_const_mul,
        hCBI.laplacePricing le_rfl hc₀ ψ (by simpa only [zero_add] using hψ_ode) hψ_nn hy (t 0),
        ← Real.exp_add, max_eq_right hy]
      congr 1
      dsimp only [A, B]
      ring
    rw [hprod_eq]
    exact (condExp_condExp_of_le (ℱ.mono le_self_add) (ℱ.le (s + t 0))).symm.trans
      ((condExp_congr_ae hpull).trans ((hCBI.markov.markov_condExp hx s (t 0) g).trans heval))

private lemma tendsto_riemannSum_of_isCadlag
    {x : ℝ≥0 → ℝ} (hx_cad : IsCadlag x) {s τ : ℝ≥0} (hst : s < τ) :
    let h : ℝ≥0 := τ - s
    let δ (n : ℕ) : ℝ≥0 := h / ((n + 1 : ℕ) : ℝ≥0)
    let S (n : ℕ) : ℝ := ∑ j : Fin (n + 1), (δ n : ℝ) * x (s + ((j : ℕ) + 1 : ℕ) * δ n)
    Tendsto S atTop (𝓝 (∫ r in (s : ℝ)..(τ : ℝ), x r.toNNReal)) := by
  intro h δ S
  have hh_pos : 0 < (h : ℝ) := NNReal.coe_pos.mpr (tsub_pos_of_lt hst)
  have hδ_pos (n : ℕ) : 0 < (δ n : ℝ) := div_pos hh_pos (by positivity)
  have hmul (n : ℕ) : ((n + 1 : ℕ) : ℝ) * (δ n : ℝ) = (τ : ℝ) - (s : ℝ) := by
    dsimp only [δ, h]
    rw [NNReal.coe_div, NNReal.coe_sub hst.le]
    push_cast
    field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
  let k_nat (n : ℕ) (r : ℝ) : ℕ := min n ⌊(r - (s : ℝ)) / (δ n : ℝ)⌋₊
  let q (n : ℕ) (r : ℝ) : ℝ≥0 := s + ((k_nat n r + 1 : ℕ) : ℝ≥0) * δ n
  have hk_le_n (n : ℕ) {r : ℝ} (hr : r ∈ Ico (s : ℝ) (τ : ℝ)) :
      ⌊(r - (s : ℝ)) / (δ n : ℝ)⌋₊ ≤ n := by
    rw [← Nat.lt_succ_iff, Nat.floor_lt (div_nonneg (sub_nonneg.mpr hr.1) (hδ_pos n).le),
      div_lt_iff₀ (hδ_pos n), hmul n]
    linarith [hr.2]
  have hS_eq (n : ℕ) : S n = ∫ r in Ico (s : ℝ) (τ : ℝ), x (q n r) := by
    let p (k : ℕ) : ℝ := (s : ℝ) + (k : ℝ) * (δ n : ℝ)
    have hpn : p (n + 1) = (τ : ℝ) := by
      dsimp only [p]
      rw [hmul n]
      ring
    have hp_ge (k : ℕ) : (s : ℝ) ≤ p k :=
      le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (hδ_pos n).le)
    have hp_le {k : ℕ} (hk : k < n + 1) : p (k + 1) ≤ (τ : ℝ) :=
      hpn ▸ add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (hδ_pos n).le) _
    have hIco_eq : Ico (s : ℝ) (τ : ℝ) = ⋃ k ∈ Finset.range (n + 1), Ico (p k) (p (k + 1)) := by
      ext r
      simp only [mem_Ico, Finset.mem_range, mem_iUnion, exists_prop]
      refine ⟨fun hr ↦ ⟨_, Nat.lt_succ_of_le (hk_le_n n hr), ?_, ?_⟩,
        fun ⟨k, hk, h1, h2⟩ ↦ ⟨(hp_ge k).trans h1, h2.trans_le (hp_le hk)⟩⟩
      · have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hr.1) (hδ_pos n).le)
        dsimp only [p]
        linarith [(le_div_iff₀ (hδ_pos n)).mp hfl]
      · have hfl := Nat.lt_floor_add_one ((r - (s : ℝ)) / (δ n : ℝ))
        dsimp only [p]
        push_cast
        linarith [(div_lt_iff₀ (hδ_pos n)).mp hfl]
    have hdisj : PairwiseDisjoint (Finset.range (n + 1) : Set ℕ) fun k ↦ Ico (p k) (p (k + 1)) :=
      fun i _ j _ hij ↦ by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · refine disjoint_left.mpr fun r h1 h2 ↦ ?_
          have hle : p (i + 1) ≤ p j :=
            add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) (hδ_pos n).le) _
          linarith [h1.2, h2.1]
        · refine disjoint_left.mpr fun r h1 h2 ↦ ?_
          have hle : p (j + 1) ≤ p i :=
            add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgt) (hδ_pos n).le) _
          linarith [h1.1, h2.2]
    have hconst : ∀ k ∈ Finset.range (n + 1), EqOn (fun r ↦ x (q n r))
        (fun _ ↦ x (s + ((k + 1 : ℕ) : ℝ≥0) * δ n)) (Ico (p k) (p (k + 1))) := fun k hk r hr ↦ by
      have h1 : (k : ℝ) ≤ (r - (s : ℝ)) / (δ n : ℝ) :=
        (le_div_iff₀ (hδ_pos n)).mpr (by
          dsimp only [p] at hr
          linarith [hr.1])
      have h2 : (r - (s : ℝ)) / (δ n : ℝ) < (k : ℝ) + 1 :=
        (div_lt_iff₀ (hδ_pos n)).mpr (by
          dsimp only [p] at hr
          push_cast at hr
          linarith [hr.2])
      dsimp only [q, k_nat]
      rw [(Nat.floor_eq_iff (le_trans k.cast_nonneg h1)).mpr ⟨h1, by exact_mod_cast h2⟩,
        min_eq_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [hIco_eq, integral_biUnion_finset (Finset.range (n + 1)) (fun _ _ ↦ measurableSet_Ico) hdisj
      fun k hk ↦ (integrableOn_const measure_Ico_lt_top.ne).congr_fun (hconst k hk).symm
        measurableSet_Ico]
    have hsum : ∑ k ∈ Finset.range (n + 1), ∫ r in Ico (p k) (p (k + 1)), x (q n r) =
        ∑ k ∈ Finset.range (n + 1), (δ n : ℝ) * x (s + ((k + 1 : ℕ) : ℝ≥0) * δ n) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hp_step : p k ≤ p (k + 1) := by
          dsimp only [p]
          push_cast
          linarith [hδ_pos n]
        rw [setIntegral_congr_fun measurableSet_Ico (hconst k hk), setIntegral_const,
          Real.volume_real_Ico_of_le hp_step, smul_eq_mul]
        congr 1
        dsimp only [p]
        push_cast
        ring
    rw [hsum, Finset.sum_range]
  have hint_eq : ∫ r in (s : ℝ)..(τ : ℝ), x r.toNNReal =
      ∫ r in Ico (s : ℝ) (τ : ℝ), x r.toNNReal := by
    rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst.le),
      MeasureTheory.integral_Ico_eq_integral_Ioc]
  obtain ⟨C, _, hC⟩ :=
    (isBounded_image_Iic_of_isCadlag hx_cad τ).exists_pos_norm_le
  have hfull (n : ℕ) : s + ((n + 1 : ℕ) : ℝ≥0) * δ n = τ := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, hmul n]
    ring
  have hq_le (n : ℕ) (r : ℝ) : q n r ≤ τ := by
    dsimp only [q, k_nat]
    rw [← hfull n]
    gcongr
    exact min_le_left _ _
  have hlim : Tendsto (fun n ↦ ∫ r in Ico (s : ℝ) (τ : ℝ), x (q n r)) atTop
      (𝓝 (∫ r in Ico (s : ℝ) (τ : ℝ), x r.toNNReal)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) (Eventually.of_forall
      fun n ↦ ((Measurable.of_discrete (f := fun k : ℕ ↦ x (s + ((k + 1 : ℕ) : ℝ≥0) * δ n))).comp
        (Measurable.min measurable_const ((show Monotone (Nat.floor : ℝ → ℕ) from
          fun _ _ h ↦ Nat.floor_mono h).measurable.comp
          ((measurable_id.sub_const _).div_const _)))).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ico] with r _
        exact hC (x (q n r)) ⟨q n r, hq_le n r, rfl⟩)
      (integrableOn_const measure_Ico_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
    have hr0 : 0 ≤ r := s.coe_nonneg.trans hr.1
    have hq_gt (n : ℕ) : r.toNNReal < q n r := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0]
      dsimp only [q, k_nat]
      have hk_lt : (r - (s : ℝ)) / (δ n : ℝ) <
          ((⌊(r - (s : ℝ)) / (δ n : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one _
      rw [min_eq_right (hk_le_n n hr), NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]
      linarith [(div_lt_iff₀ (hδ_pos n)).mp hk_lt]
    have hq_dist : Tendsto (fun n ↦ q n r) atTop (𝓝 r.toNNReal) := by
      rw [← NNReal.tendsto_coe, Real.coe_toNNReal r hr0, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hh_pos)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hpos_sub : 0 < (q n r : ℝ) - r :=
        sub_pos.mpr (by simpa only [Real.coe_toNNReal r hr0] using NNReal.coe_lt_coe.mpr (hq_gt n))
      rw [Real.dist_eq, abs_of_pos hpos_sub]
      have hk_ge := (le_div_iff₀ (hδ_pos n)).mp
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hr.1) (hδ_pos n).le))
      have hle_δ : (q n r : ℝ) - r ≤ (δ n : ℝ) := by
        dsimp only [q, k_nat]
        rw [min_eq_right (hk_le_n n hr), NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]
        push_cast
        linarith
      have hδ_lt : (δ n : ℝ) < ε := by
        dsimp only [δ, h]
        rw [NNReal.coe_div, NNReal.coe_sub hst.le]
        push_cast
        have h1 := mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) (by gcongr : ((N : ℝ) + 1) ≤ (n : ℝ) + 1))
          hh_pos.le
        have h2 := (mul_lt_mul_of_pos_left hN hh_pos).trans_eq (mul_div_cancel₀ ε hh_pos.ne')
        have hdiv_rw : ((τ : ℝ) - (s : ℝ)) / ((n : ℝ) + 1) = (h : ℝ) * (1 / ((n : ℝ) + 1)) := by
          rw [NNReal.coe_sub hst.le]
          ring
        rw [hdiv_rw]
        exact h1.trans_lt h2
      linarith
    exact (hx_cad.isRightContinuous r.toNNReal).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_dist
        (Eventually.of_forall hq_gt))
  simpa only [← hS_eq, ← hint_eq] using hlim

/-- Conditional discount-Laplace Markov shift for any conservative CBI family: for every $x \ge 0$,
$0 \le s \le \tau$, and $\lambda \ge 0$, conditioning $\exp(-\int_s^\tau R_r\,\mathrm{d}r -
\lambda R_\tau)$ on $\mathcal{F}_s$ under $P_x$ yields the shifted expectation started from
$R_s$. -/
theorem IsConservativeCBIFamily.condExp_discount_shift
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hCBI : IsConservativeCBIFamily params ℱ P R) :
    ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ (s τ : ℝ≥0), s ≤ τ → ∀ ⦃lam : ℝ⦄, 0 ≤ lam →
      (P x)[fun ω ↦ Real.exp
          (-(∫ r in (s : ℝ)..(τ : ℝ), R r.toNNReal ω) - lam * R τ ω) | ℱ s]
        =ᵐ[P x]
      fun ω ↦ ∫ ω', Real.exp
          (-(∫ r in (0 : ℝ)..((τ : ℝ) - (s : ℝ)), R r.toNNReal ω') - lam * R (τ - s) ω')
        ∂(P (R s ω)) := by
  intro x hx s τ hsτ lam hlam
  let _ : IsProbabilityMeasure (P x) := hCBI.markov.isProbabilityMeasure hx
  rcases eq_or_lt_of_le hsτ with rfl | hst
  · simp only [sub_self, intervalIntegral.integral_same, neg_zero, zero_sub, tsub_self]
    have hsm : StronglyMeasurable[ℱ s] (fun ω ↦ Real.exp (-(lam * R s ω))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).comp_stronglyMeasurable
        (hCBI.markov.stronglyAdapted s)
    have hint : Integrable (fun ω ↦ Real.exp (-(lam * R s ω))) (P x) :=
      Integrable.of_bound (hsm.mono (ℱ.le s)).aestronglyMeasurable 1
        ((hCBI.markov.ae_nonneg hx).mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
          exact mul_nonneg hlam (hω s))
    refine (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s) hsm hint)).trans ?_
    filter_upwards [hCBI.markov.ae_nonneg hx] with ω hω
    let _ : IsProbabilityMeasure (P (R s ω)) := hCBI.markov.isProbabilityMeasure (hω s)
    have hcongr : (fun ω' ↦ Real.exp (-(lam * R 0 ω'))) =ᵐ[P (R s ω)]
        fun _ ↦ Real.exp (-(lam * R s ω)) :=
      (hCBI.markov.ae_init (hω s)).mono fun _ hω' ↦ by
        dsimp only
        rw [hω']
    rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, probReal_univ, one_mul]
  · let h : ℝ≥0 := τ - s
    let δ (n : ℕ) : ℝ≥0 := h / ((n + 1 : ℕ) : ℝ≥0)
    let t_n (n : ℕ) (j : Fin (n + 1)) : ℝ≥0 := ((j : ℕ) + 1 : ℕ) * δ n
    let c_n (n : ℕ) (j : Fin (n + 1)) : ℝ := if (j : ℕ) = n then (δ n : ℝ) + lam else (δ n : ℝ)
    have ht_mono (n : ℕ) : Monotone (t_n n) := fun _ _ hij ↦
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hij 1)) (δ n).coe_nonneg
    have hc_nn (n : ℕ) (j : Fin (n + 1)) : 0 ≤ c_n n j := by
      dsimp only [c_n]
      split_ifs
      exacts [add_nonneg (δ n).coe_nonneg hlam, (δ n).coe_nonneg]
    let F_n (n : ℕ) (ω : Ω) : ℝ :=
      ∏ j : Fin (n + 1), Real.exp (-c_n n j * max 0 (R (s + t_n n j) ω))
    let G_n (n : ℕ) (ω' : Ω) : ℝ :=
      ∏ j : Fin (n + 1), Real.exp (-c_n n j * max 0 (R (t_n n j) ω'))
    let F (ω : Ω) : ℝ := Real.exp (-(∫ r in (s : ℝ)..(τ : ℝ), R r.toNNReal ω) - lam * R τ ω)
    let G (ω' : Ω) : ℝ :=
      Real.exp (-(∫ r in (0 : ℝ)..((τ : ℝ) - (s : ℝ)), R r.toNNReal ω') - lam * R h ω')
    have hcoeff_eq (n : ℕ) (x_fn : ℝ≥0 → ℝ) :
        (∏ j : Fin (n + 1), Real.exp (-c_n n j * x_fn (t_n n j))) =
        Real.exp (-(∑ j : Fin (n + 1), (δ n : ℝ) * x_fn (t_n n j)) - lam * x_fn h) := by
      rw [← Real.exp_sum]
      congr 1
      let j₀ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      have hlast : t_n n j₀ = h := by
        apply NNReal.coe_injective
        dsimp only [t_n, δ, j₀]
        rw [NNReal.coe_mul, NNReal.coe_div]
        push_cast
        field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, (-c_n n j * x_fn (t_n n j)) =
          ∑ j ∈ Finset.univ.erase j₀, -((δ n : ℝ) * x_fn (t_n n j)) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjne : (j : ℕ) ≠ n := fun hjn ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hjn)
          simp [c_n, hjne]
      rw [← Finset.add_sum_erase Finset.univ (f := fun j ↦ -c_n n j * x_fn (t_n n j))
          (Finset.mem_univ j₀), hrest,
        ← Finset.sum_neg_distrib (f := fun j ↦ (δ n : ℝ) * x_fn (t_n n j)),
        ← Finset.add_sum_erase Finset.univ (f := fun j ↦ -((δ n : ℝ) * x_fn (t_n n j)))
          (Finset.mem_univ j₀), hlast]
      dsimp only [c_n, j₀]
      simp only [↓reduceIte]
      ring
    have hF_tend : ∀ᵐ ω ∂(P x), Tendsto (fun n ↦ F_n n ω) atTop (𝓝 (F ω)) :=
      (hCBI.markov.ae_nonneg hx).mono fun ω hω ↦ by
        have hRS := tendsto_riemannSum_of_isCadlag (hCBI.markov.isCadlag ω) hst
        have hEq : (fun n ↦ F_n n ω) = fun n ↦ Real.exp
            (-(∑ j : Fin (n + 1), (δ n : ℝ) * R (s + t_n n j) ω) - lam * R τ ω) :=
          funext fun n ↦ by
            dsimp only [F_n]
            simp_rw [fun u ↦ max_eq_right (hω u)]
            have hsh := hcoeff_eq n (fun u ↦ R (s + u) ω)
            dsimp only [h] at hsh
            rwa [add_tsub_cancel_of_le hst.le] at hsh
        rw [hEq]
        exact Real.continuous_exp.continuousAt.tendsto.comp (hRS.neg.sub_const (lam * R τ ω))
    have hG_tend : ∀ ⦃y : ℝ⦄, 0 ≤ y →
        Tendsto (fun n ↦ ∫ ω', G_n n ω' ∂(P y)) atTop (𝓝 (∫ ω', G ω' ∂(P y))) := by
      intro y hy
      let _ : IsProbabilityMeasure (P y) := hCBI.markov.isProbabilityMeasure hy
      have hG_ae : ∀ᵐ ω' ∂(P y), Tendsto (fun n ↦ G_n n ω') atTop (𝓝 (G ω')) :=
        (hCBI.markov.ae_nonneg hy).mono fun ω' hω' ↦ by
          have hRS := tendsto_riemannSum_of_isCadlag (hCBI.markov.isCadlag ω')
            (show (0 : ℝ≥0) < h from tsub_pos_of_lt hst)
          simp only [tsub_zero, zero_add, NNReal.coe_zero] at hRS
          have hEq : (fun n ↦ G_n n ω') = fun n ↦ Real.exp
              (-(∑ j : Fin (n + 1), (δ n : ℝ) * R (t_n n j) ω') - lam * R h ω') :=
            funext fun n ↦ by
              dsimp only [G_n]
              simp_rw [fun u ↦ max_eq_right (hω' u)]
              exact hcoeff_eq n (R · ω')
          have hGrw : G ω' = Real.exp (-(∫ r in (0 : ℝ)..(h : ℝ), R r.toNNReal ω') -
              lam * R h ω') := by
            dsimp only [G]
            rw [NNReal.coe_sub hst.le]
          rw [hEq, hGrw]
          exact Real.continuous_exp.continuousAt.tendsto.comp (hRS.neg.sub_const (lam * R h ω'))
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (finsetProd_exp_sm_bd_int hCBI.markov (t_n n) (hc_nn n)).1.aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ ae_of_all _ (finsetProd_exp_sm_bd_int hCBI.markov (t_n n) (hc_nn n)).2.1) hG_ae
    have hAB_ex : ∀ n : ℕ, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
        (∀ ⦃y : ℝ⦄, 0 ≤ y → ∫ ω', G_n n ω' ∂(P y) = Real.exp (-A - B * y)) ∧
        ((P x)[F_n n | ℱ s] =ᵐ[P x] fun ω ↦ Real.exp (-A - B * max 0 (R s ω))) := fun n ↦ by
      obtain ⟨A, B, hA, hB, hce⟩ := condExp_prod_exp_of_isConservativeCBIFamily hCBI
        hCBI.isConservative (n + 1) (t_n n) (ht_mono n) (c_n n) (hc_nn n)
      refine ⟨A, B, hA, hB, fun y hy ↦ ?_, hce hx s⟩
      let _ : IsProbabilityMeasure (P y) := hCBI.markov.isProbabilityMeasure hy
      have hcongr_ce : (P y)[G_n n | ℱ 0] =ᵐ[P y] fun _ ↦ Real.exp (-A - B * y) := by
        filter_upwards [hce hy 0, hCBI.markov.ae_init hy] with ω' hce' hinit'
        have hrhs : Real.exp (-A - B * max 0 (R 0 ω')) = Real.exp (-A - B * y) := by
          rw [hinit', max_eq_right hy]
        simpa only [zero_add, G_n] using hce'.trans hrhs
      rw [← integral_condExp (ℱ.le 0) (f := G_n n), integral_congr_ae hcongr_ce,
        integral_const, smul_eq_mul, probReal_univ, one_mul]
    choose A_n B_n hA_n hB_n hG_eval hF_ce using hAB_ex
    let M_n (n : ℕ) (ω : Ω) : ℝ := Real.exp (-A_n n - B_n n * max 0 (R s ω))
    have hM_meas (n : ℕ) : Measurable (M_n n) :=
      (Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul
        (continuous_const.max continuous_id)))).measurable.comp
        ((hCBI.markov.stronglyAdapted s).mono (ℱ.le s)).measurable
    have hM_tend : ∀ᵐ ω ∂(P x), Tendsto (fun n ↦ M_n n ω) atTop
        (𝓝 (∫ ω', G ω' ∂(P (R s ω)))) :=
      (hCBI.markov.ae_nonneg hx).mono fun ω hω ↦ by
        have hMeq : (fun n ↦ M_n n ω) = fun n ↦ ∫ ω', G_n n ω' ∂(P (R s ω)) :=
          funext fun n ↦ by
            dsimp only [M_n]
            rw [max_eq_right (hω s), ← hG_eval n (hω s)]
        rw [hMeq]
        exact hG_tend (hω s)
    let H : Ω → ℝ := (P x)[F | ℱ s]
    have hH_meas : Measurable H := (stronglyMeasurable_condExp.mono (ℱ.le s)).measurable
    have hF_sm : StronglyMeasurable F := by
      have hadp := hCBI.markov.stronglyAdapted
      have hadp_I := (hadp.isStronglyProgressive_of_isRightContinuous
        fun ω ↦ (hCBI.markov.isCadlag ω).isRightContinuous).stronglyAdapted_timeIntegral
      have hdiff (ω : Ω) : (∫ r in (s : ℝ)..(τ : ℝ), R r.toNNReal ω) =
          (∫ r in (0 : ℝ)..(τ : ℝ), R r.toNNReal ω) -
            ∫ r in (0 : ℝ)..(s : ℝ), R r.toNNReal ω := by
        let xPath : SkorokhodSpace ℝ := ⟨fun u ↦ R u ω, hCBI.markov.isCadlag ω⟩
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (xPath.intervalIntegrable 0 (s : ℝ)) (xPath.intervalIntegrable (s : ℝ) (τ : ℝ))
        dsimp only [xPath, SkorokhodSpace.coe_mk] at hadj
        linarith
      simp_rw [F, hdiff]
      exact Real.continuous_exp.comp_stronglyMeasurable ((((hadp_I τ).mono (ℱ.le τ)).sub
        ((hadp_I s).mono (ℱ.le s))).neg.sub (((hadp τ).mono (ℱ.le τ)).const_mul _))
    have hF_bd : ∀ᵐ ω ∂(P x), ‖F ω‖ ≤ 1 := (hCBI.markov.ae_nonneg hx).mono fun ω hω ↦ by
      have hI := intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_le_coe.mpr hst.le)
        fun r _ ↦ hω r.toNNReal
      dsimp only [F]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      linarith [mul_nonneg hlam (hω τ)]
    have hF_int : Integrable F (P x) := Integrable.of_bound hF_sm.aestronglyMeasurable 1 hF_bd
    have hFn_props (n : ℕ) : StronglyMeasurable (F_n n) ∧ (∀ ω, ‖F_n n ω‖ ≤ 1) ∧
        Integrable (F_n n) (P x) := by
      have hp := finsetProd_exp_sm_bd_int hCBI.markov (fun j ↦ s + t_n n j) (hc_nn n)
      exact ⟨hp.1, hp.2.1, hp.2.2 hx⟩
    have hL1_tend : Tendsto (fun n ↦ ∫⁻ ω, ‖M_n n ω - H ω‖ₑ ∂(P x)) atTop (𝓝 0) := by
      have hnorm_tend : Tendsto (fun n ↦ ∫ ω, ‖F_n n ω - F ω‖ ∂(P x)) atTop (𝓝 0) := by
        have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
          (fun n ↦ ((hFn_props n).1.sub hF_sm).norm.aestronglyMeasurable) (integrable_const 2)
          (fun n ↦ hF_bd.mono fun ω hω ↦ by
            rw [Real.norm_eq_abs, abs_norm]
            exact (norm_sub_le (F_n n ω) (F ω)).trans (by linarith [(hFn_props n).2.1 ω, hω]))
          (hF_tend.mono fun ω hω ↦ by
            simpa only [Pi.sub_apply, sub_self, norm_zero] using (hω.sub_const (F ω)).norm)
        simpa only [Pi.sub_apply, integral_const, smul_zero] using hdom
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hnorm_tend)
        (fun _ ↦ _root_.zero_le) fun n ↦ ?_
      have hMH_eq : (fun ω ↦ ‖M_n n ω - H ω‖) =ᵐ[P x]
          fun ω ↦ ‖(P x)[F_n n - F | ℱ s] ω‖ := by
        filter_upwards [hF_ce n, condExp_sub (m := ℱ s) (hFn_props n).2.2 hF_int] with ω h1 h2
        dsimp only [M_n, H]
        rw [← h1, h2, Pi.sub_apply]
      have hMH_int : Integrable (fun ω ↦ ‖M_n n ω - H ω‖) (P x) :=
        ((Integrable.of_bound (hM_meas n).stronglyMeasurable.aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by
            have hle := mul_nonneg (hB_n n) (le_max_left (0 : ℝ) (R s ω))
            dsimp only [M_n]
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (by linarith [hA_n n, hle]))).sub
          integrable_condExp).norm
      have hlint_rw : ∫⁻ ω, ‖M_n n ω - H ω‖ₑ ∂(P x) =
          ENNReal.ofReal (∫ ω, ‖M_n n ω - H ω‖ ∂(P x)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hMH_int (ae_of_all _ fun _ ↦ norm_nonneg _)]
        exact lintegral_congr_ae (ae_of_all _ fun ω ↦
          (eNorm_norm _).symm.trans (Real.eNorm_eq_ofReal (norm_nonneg _)))
      rw [hlint_rw]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_congr_ae hMH_eq]
      simpa only [Pi.sub_apply] using integral_norm_condExp_le (F_n n - F)
    have hH'_ae : H =ᵐ[P x] fun ω ↦ ∫ ω', G ω' ∂(P (R s ω)) := by
      let H' : Ω → ℝ := fun ω ↦ ∫ ω', G ω' ∂(P (R s ω))
      have hfatou : ∫⁻ ω, ‖H' ω - H ω‖ₑ ∂(P x) ≤
          liminf (fun n ↦ ∫⁻ ω, ‖M_n n ω - H ω‖ₑ ∂(P x)) atTop := by
        rw [lintegral_congr_ae (hM_tend.mono fun ω hω ↦
          ((hω.sub_const (H ω)).eNorm).liminf_eq.symm)]
        exact lintegral_liminf_le fun n ↦ ((hM_meas n).sub hH_meas).eNorm
      rw [hL1_tend.liminf_eq] at hfatou
      have hae_sub : ∀ᵐ ω ∂(P x), ‖H' ω - H ω‖ₑ = 0 :=
        (lintegral_eq_zero_iff' (AEMeasurable.eNorm ((aemeasurable_of_tendsto_metrizable_ae atTop
          (fun n ↦ (hM_meas n).aemeasurable) hM_tend).sub hH_meas.aemeasurable))).mp
          (le_antisymm hfatou _root_.zero_le)
      filter_upwards [hae_sub] with ω hω
      exact (sub_eq_zero.mp (eNorm_eq_zero.mp hω)).symm
    simpa only [H, F, G, (NNReal.coe_sub hst.le).symm] using hH'_ae

/-- Every conservative CBI family admits $C^1([0, \infty))$ canonical Riccati bond exponents
$(A, B)$ with $A(0) = B(0) = 0$ making `discountedBondProcess R A B T` a true martingale under
every $P_x$ ($x \ge 0$, $T \ge 0$), and hence generates an affine bond market. -/
theorem IsConservativeCBIFamily.exists_martingale_discountedBondProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hCBI : IsConservativeCBIFamily params ℱ P R) :
    (∃ A B : ℝ → ℝ, ContDiffOn ℝ 1 A (Ici 0) ∧ ContDiffOn ℝ 1 B (Ici 0) ∧
      A 0 = 0 ∧ B 0 = 0 ∧
      ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
        Martingale (discountedBondProcess R A B T) ℱ (P x)) ∧
    GeneratesAffineBondMarket ℱ P R := by
  obtain ⟨_, B, _, hB_c1, _, _, hB_ode, hAB_nn, _, _⟩ :=
    exists_affineBondExponents_of_cbiParams params
  have hB_nn : ∀ ⦃v : ℝ⦄, 0 ≤ v → 0 ≤ B v := fun _ hv ↦ (hAB_nn hv).2
  obtain ⟨hA_c1, hA0, hB0, hmart, hgen⟩ :=
    hCBI.martingale_discountedBondProcess_of_condExp hB_c1 hB_ode hB_nn
      hCBI.condExp_discount_shift
  exact ⟨⟨_, B, hA_c1, hB_c1, hA0, hB0, hmart⟩, hgen⟩

end ProbabilityTheory
