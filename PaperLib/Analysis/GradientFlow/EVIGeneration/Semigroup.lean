/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.EVIGeneration.CauchyComparison
public import TauCeti.Analysis.GradientFlow.EVI.Semigroup

import TauCeti.Analysis.GradientFlow.MinimizingMovement
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.SpecificLimits.DiscreteGronwall

/-!
# Ambrosio–Gigli–Savaré Generation of EVI Gradient Flow Semigroups

Combining the quantitative two-chain Cauchy comparison bounds for minimizing-movement interpolants
with completeness of the ambient metric space yields closedness of `TauCeti.eviDomain`, uniform
convergence on compact intervals `[0, T]` to unique `EVI_λ` trajectories, the domain identification
`TauCeti.eviDomain lam φ = closure {x | φ x ≠ ⊤}`, and global `EVI_λ` generation on Hadamard
(`CAT(0)`) spaces.

## Main declarations

* `TauCeti.ne_bot_of_nonempty_eviDomain`: nonemptiness of `eviDomain lam φ` prevents `φ` from
  taking the value `⊥`.
* `TauCeti.isClosed_eviDomain` and `TauCeti.eviDomain_eq_closure_of_subset`: closedness of
  `eviDomain lam φ` on complete metric spaces.
* `TauCeti.HasUniformPenalizedResolvent.tendstoUniformlyOn_movementInterpolant`: Ambrosio–Gigli–
  Savaré uniform convergence of minimizing-movement interpolants on `[0, T]`.
* `TauCeti.HasUniformPenalizedResolvent.eviDomain_eq_closure`,
  `TauCeti.HasUniformPenalizedResolvent.exists_isEVISolution_and_eqOn`, and
  `TauCeti.GeodesicallyConvex.eviDomain_eq_closure`: `EVI_λ` semigroup generation on complete
  metric and Hadamard spaces.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Ambrosio–Gigli–Savaré generation of EVI gradient flows -/

section EVIPrelims

variable {X : Type*} [PseudoMetricSpace X]

/-- If a lower semicontinuous energy `φ` admits at least one `EVI_lam` trajectory, then `φ` never
takes the value `⊥`. -/
theorem ne_bot_of_nonempty_eviDomain {lam : ℝ} {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hne : (eviDomain lam φ).Nonempty) (x : X) : φ x ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨u, hu, -⟩ := mem_eviDomain.1 hx₀
  intro hx
  have hle := hu.apply_le hlsc (y := x) one_pos
  rw [hx, EReal.bot_add] at hle
  exact hu.apply_ne_bot one_pos (le_bot_iff.1 hle)

private lemma continuousOn_of_dist_sq_le {u : ℝ → X} {C K : ℝ} (hC : 0 ≤ C) (hK : 0 < K)
    (h : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      dist (u s) (u t) ^ 2 ≤ 2 * (t - s) * C * (1 + Real.exp (8 * t / K))) :
    ContinuousOn u (Ici 0) := by
  intro t₀ (ht₀ : 0 ≤ t₀)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set B := 2 * C * (1 + Real.exp (8 * (t₀ + 1) / K)) + 1
  have hB : 0 < B := by positivity
  set δ := min 1 (ε ^ 2 / B)
  refine ⟨δ, lt_min one_pos (div_pos (sq_pos_of_pos hε) hB), fun t (ht : 0 ≤ t) hdist ↦ ?_⟩
  have ht_le : t ≤ t₀ + 1 := by
    have := (abs_lt.1 (Real.dist_eq t t₀ ▸ hdist)).2
    linarith [min_le_left 1 (ε ^ 2 / B)]
  have hsq : dist (u t) (u t₀) ^ 2 ≤ |t - t₀| * B := by
    rcases le_total t₀ t with hle | hle
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.2 hle)]
      calc dist (u t₀) (u t) ^ 2
          ≤ 2 * (t - t₀) * C * (1 + Real.exp (8 * t / K)) := h ht₀ hle
        _ ≤ 2 * (t - t₀) * C * (1 + Real.exp (8 * (t₀ + 1) / K)) := by gcongr
        _ ≤ (t - t₀) * B := by
            rw [show 2 * (t - t₀) * C * (1 + Real.exp (8 * (t₀ + 1) / K)) =
              (t - t₀) * (B - 1) by dsimp [B]; ring]
            nlinarith [sub_nonneg.2 hle]
    · rw [abs_of_nonpos (sub_nonpos.2 hle)]
      calc dist (u t) (u t₀) ^ 2
          ≤ 2 * (t₀ - t) * C * (1 + Real.exp (8 * t₀ / K)) := h ht hle
        _ ≤ 2 * (t₀ - t) * C * (1 + Real.exp (8 * (t₀ + 1) / K)) := by gcongr; linarith
        _ ≤ -(t - t₀) * B := by
            rw [show 2 * (t₀ - t) * C * (1 + Real.exp (8 * (t₀ + 1) / K)) =
              (t₀ - t) * (B - 1) by dsimp [B]; ring]
            nlinarith [sub_nonneg.2 hle]
  have hlt_sq : dist (u t) (u t₀) ^ 2 < ε ^ 2 := by
    calc dist (u t) (u t₀) ^ 2 ≤ |t - t₀| * B := hsq
      _ < δ * B := mul_lt_mul_of_pos_right (Real.dist_eq t t₀ ▸ hdist) hB
      _ ≤ ε ^ 2 / B * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
      _ = ε ^ 2 := div_mul_cancel₀ _ hB.ne'
  nlinarith [dist_nonneg (x := u t) (y := u t₀)]

private lemma exists_ref_step_and_energy_bound {lam : ℝ} {τ_star : ℝ≥0} {φ : X → EReal}
    (h : HasUniformPenalizedResolvent lam τ_star φ) {x₀ : X} (hx₀ : φ x₀ ≠ ⊤)
    {U : ℝ≥0 → ℕ → X} (hU0 : ∀ τ ∈ Ioo 0 τ_star, U τ 0 = x₀)
    (hU : ∀ τ ∈ Ioo 0 τ_star, ∀ n, U τ (n + 1) ∈ moreauYosidaResolvent φ τ (U τ n)) :
    ∃ (τ₀ τ₁ : ℝ≥0) (M₀ E₀ : ℝ),
      0 < τ₀ ∧ 0 < τ₁ ∧ τ₁ < τ_star ∧ 0 ≤ E₀ - M₀ ∧
      moreauYosida φ τ₀ x₀ = (M₀ : EReal) ∧ φ x₀ = (E₀ : EReal) ∧
      (∀ ⦃τ : ℝ≥0⦄, τ ≤ τ₁ → 4 * τ ≤ τ₀ ∧ |lam| * (τ : ℝ) ≤ 1 / 4) ∧
      ∀ ⦃τ : ℝ≥0⦄, τ ∈ Ioc 0 τ₁ → ∀ ⦃T : ℝ⦄, 0 ≤ T →
        (φ x₀).toReal - (φ (U τ ⌈T / τ⌉₊)).toReal ≤
          (E₀ - M₀) * (1 + Real.exp (8 / (τ₀ : ℝ) * (T + τ₁))) := by
  set τ₀ : ℝ≥0 := min (τ_star / 2) (Real.toNNReal (1 + |lam|)⁻¹)
  have hτ₀_pos : 0 < τ₀ := lt_min (half_pos h.pos) (Real.toNNReal_pos.2 (by positivity))
  have hτ₀_lt : τ₀ < τ_star := (min_le_left _ _).trans_lt (half_lt_self h.pos)
  set τ₁ : ℝ≥0 := τ₀ / 4
  have hτ₁_pos : 0 < τ₁ := by positivity
  have hτ₁_lt : τ₁ < τ_star := (div_lt_self hτ₀_pos (by norm_num)).trans hτ₀_lt
  have hstep : ∀ ⦃τ : ℝ≥0⦄, τ ≤ τ₁ → 4 * τ ≤ τ₀ ∧ |lam| * (τ : ℝ) ≤ 1 / 4 := fun {τ} hτ ↦ by
    refine ⟨(mul_le_mul_of_nonneg_left hτ (by norm_num)).trans_eq
      (mul_div_cancel₀ τ₀ (by norm_num)), ?_⟩
    have hτ_le : (τ : ℝ) ≤ (1 + |lam|)⁻¹ / 4 :=
      (NNReal.coe_le_coe.2 hτ).trans (div_le_div_of_nonneg_right
        ((NNReal.coe_le_coe.2 (min_le_right _ _)).trans
          (Real.coe_toNNReal _ (by positivity)).le) (by norm_num))
    have h1 : |lam| * (1 + |lam|)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith [abs_nonneg lam]
    calc |lam| * (τ : ℝ) ≤ |lam| * ((1 + |lam|)⁻¹ / 4) :=
          mul_le_mul_of_nonneg_left hτ_le (abs_nonneg lam)
      _ = |lam| * (1 + |lam|)⁻¹ / 4 := by ring
      _ ≤ 1 / 4 := by linarith
  obtain ⟨w₀, hw₀⟩ := h.moreauYosidaResolvent_nonempty_of_ne_top hτ₀_pos hτ₀_lt hx₀
  have hmy_bot : moreauYosida φ τ₀ x₀ ≠ ⊥ := by
    rw [← (mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hw₀).2]
    exact fun hbot ↦ (EReal.add_eq_bot_iff.1 hbot).elim (h.isProper.ne_bot w₀)
      (EReal.coe_ennreal_ne_bot _)
  have hmy_top : moreauYosida φ τ₀ x₀ ≠ ⊤ :=
    ne_top_of_le_ne_top hx₀ (moreauYosida_le_self φ τ₀ x₀)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, moreauYosida φ τ₀ x₀ = M₀ :=
    ⟨_, (EReal.coe_toReal hmy_top hmy_bot).symm⟩
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, φ x₀ = E₀ :=
    ⟨_, (EReal.coe_toReal hx₀ (h.isProper.ne_bot x₀)).symm⟩
  have hEM : 0 ≤ E₀ - M₀ := by
    have := moreauYosida_le_self φ τ₀ x₀; rw [hM₀, hE₀, EReal.coe_le_coe_iff] at this; linarith
  refine ⟨τ₀, τ₁, M₀, E₀, hτ₀_pos, hτ₁_pos, hτ₁_lt, hEM, hM₀, hE₀, hstep,
    fun {τ} hτ {T} hT ↦ ?_⟩
  have hτ_mem : τ ∈ Ioo 0 τ_star := ⟨hτ.1, hτ.2.trans_lt hτ₁_lt⟩
  have hlow := le_apply_of_forall_mem_moreauYosidaResolvent (hU τ hτ_mem) hτ.1 (hstep hτ.2).1
    (hU0 τ hτ_mem ▸ hM₀) (hU0 τ hτ_mem ▸ hE₀) ⌈T / τ⌉₊
  have htop_n : φ (U τ ⌈T / τ⌉₊) ≠ ⊤ := ne_top_of_le_ne_top hx₀
    (hU0 τ hτ_mem ▸ antitone_comp_of_forall_mem_moreauYosidaResolvent (hU τ hτ_mem) (Nat.zero_le _))
  have hreal := EReal.toReal_le_toReal hlow (EReal.coe_ne_bot _) htop_n
  rw [EReal.toReal_coe] at hreal
  have hτ₀' : (0 : ℝ) < τ₀ := NNReal.coe_pos.2 hτ₀_pos
  have hexp : (1 + 8 * (τ : ℝ) / τ₀) ^ ⌈T / τ⌉₊ ≤ Real.exp (8 / (τ₀ : ℝ) * (T + τ₁)) := by
    have h1 := one_add_mul_pow_ceil_div_le_exp (a := 8 / (τ₀ : ℝ)) (τ := τ) (t := T)
      (by positivity) (add_nonneg hT τ.2)
    rw [show 8 * (τ : ℝ) / τ₀ = 8 / (τ₀ : ℝ) * τ by ring]
    exact h1.trans (Real.exp_le_exp.2 (by gcongr; exact NNReal.coe_le_coe.2 hτ.2))
  rw [hE₀, EReal.toReal_coe]
  nlinarith [mul_le_mul_of_nonneg_left hexp hEM]

end EVIPrelims

section AGSGeneration

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- **Closedness of `eviDomain`.** On any complete metric space, for any lower semicontinuous
energy `φ : X → EReal` and `lam : ℝ`, `eviDomain lam φ` is closed in `X`. -/
theorem isClosed_eviDomain (lam : ℝ) {φ : X → EReal} (hlsc : LowerSemicontinuous φ) :
    IsClosed (eviDomain lam φ) := by
  refine isSeqClosed_iff_isClosed.1 fun x x_inf hx hx_lim ↦ ?_
  have hbot : ∀ z, φ z ≠ ⊥ := ne_bot_of_nonempty_eviDomain hlsc ⟨x 0, hx 0⟩
  set u : ℕ → ℝ → X := fun k t ↦ eviFlow lam φ t.toNNReal (x k)
  have hu (k : ℕ) : IsEVISolution lam φ (u k) := isEVISolution_eviFlow (hx k)
  have hy₀ : φ (u 0 1) ≠ ⊤ := (hu 0).apply_ne_top one_pos
  have hcontr (k j : ℕ) (t : ℝ) :
      dist (u k t) (u j t) ≤ Real.exp (-(lam * t.toNNReal)) * dist (x k) (x j) :=
    dist_eviFlow_le hlsc (hx k) (hx j) t.toNNReal
  have hcauchy (t : ℝ) : CauchySeq (fun k ↦ u k t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set C := Real.exp (-(lam * (t.toNNReal : ℝ)))
    have hC : 0 < C := Real.exp_pos _
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx_lim.cauchySeq (ε / C) (div_pos hε hC)
    exact ⟨N, fun k hk j hj ↦ (hcontr k j t).trans_lt
      ((mul_lt_mul_of_pos_left (hN k hk j hj) hC).trans_eq (mul_div_cancel₀ ε hC.ne'))⟩
  choose u_inf hu_lim using fun t ↦ cauchySeq_tendsto_of_complete (hcauchy t)
  have hu_zero : u_inf 0 = x_inf := tendsto_nhds_unique (hu_lim 0) (by simpa [u] using hx_lim)
  have hcont_Icc (T : ℝ) (hT : 0 ≤ T) : ContinuousOn u_inf (Icc 0 T) := by
    set K := Real.exp (max (-lam) 0 * T)
    have hK_pos : 0 < K := Real.exp_pos _
    have hbd (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
        dist (u k t) (u_inf t) ≤ K * dist (x k) x_inf := by
      have hexp_le : Real.exp (-(lam * (t.toNNReal : ℝ))) ≤ K := by
        rw [Real.coe_toNNReal t ht.1]
        exact Real.exp_le_exp.2 (by
          nlinarith [le_max_left (-lam) 0, le_max_right (-lam) 0, ht.1, ht.2])
      exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (hu_lim t))
        ((tendsto_const_nhds.dist hx_lim).const_mul K) (Eventually.of_forall fun j ↦
          (hcontr k j t).trans (mul_le_mul_of_nonneg_right hexp_le dist_nonneg))
    have hunif : TendstoUniformlyOn u u_inf atTop (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hx_lim.eventually (Metric.ball_mem_nhds x_inf (div_pos hε hK_pos))]
        with k hk t ht
      rw [dist_comm]
      exact (hbd k ht).trans_lt ((mul_lt_mul_of_pos_left (Metric.mem_ball.1 hk) hK_pos).trans_eq
        (mul_div_cancel₀ ε hK_pos.ne'))
    exact hunif.continuousOn
      (Eventually.of_forall fun k ↦ (hu k).continuousOn.mono Icc_subset_Ici_self).frequently
  have hcont : ContinuousOn u_inf (Ici 0) := fun t₀ (ht₀ : 0 ≤ t₀) ↦
    ((hcont_Icc (t₀ + 1) (by linarith)) t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio (t₀ + 1), isOpen_Iio, mem_Iio.2 (by linarith),
        fun _ hr ↦ ⟨hr.2, hr.1.le⟩⟩)
  have hreg : ∀ y, φ y ≠ ⊤ → ∀ s t : ℝ, 0 ≤ s → s < t →
      φ (u_inf t) ≤ φ y + (((dist (u_inf s) y ^ 2 - Real.exp (lam * (t - s)) *
        dist (u_inf t) y ^ 2) / (2 * ∫ r in 0..(t - s), Real.exp (lam * r)) : ℝ) : EReal) := by
    intro y hy s t hs hst
    set b := (φ y).toReal
    have hb : φ y = (b : EReal) := (EReal.coe_toReal hy (hbot y)).symm
    set C : X → X → ℝ := fun p q ↦
      (dist p y ^ 2 - Real.exp (lam * (t - s)) * dist q y ^ 2) /
        (2 * ∫ r in 0..(t - s), Real.exp (lam * r))
    rw [hb, ← EReal.coe_add]
    by_contra! hgt
    obtain ⟨r, hbr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
    have hev := (hu_lim t).eventually ((hlsc.isOpen_preimage (r : EReal)).mem_nhds hr)
    have hCr : Tendsto (fun k ↦ b + C (u k s) (u k t)) atTop (𝓝 (b + C (u_inf s) (u_inf t))) :=
      tendsto_const_nhds.add
        ((((hu_lim s).dist tendsto_const_nhds).pow 2 |>.sub
          (((hu_lim t).dist tendsto_const_nhds).pow 2 |>.const_mul _)).div_const _)
    refine not_le_of_gt (EReal.coe_lt_coe_iff.1 hbr) (ge_of_tendsto hCr (hev.mono fun k hk ↦ ?_))
    have hk' := (mem_Ioi.1 hk).le.trans ((hu k).apply_le_of_nonneg hlsc hs hst (y := y))
    rw [hb, ← EReal.coe_add, EReal.coe_le_coe_iff] at hk'; exact hk'
  exact mem_eviDomain.2
    ⟨u_inf, isEVISolution_of_apply_le hlsc hcont ⟨u 0 1, hy₀⟩ (fun t _ ↦ hbot (u_inf t)) hreg,
      hu_zero⟩

/-- On a complete metric space with lower semicontinuous `φ`, `{x | φ x ≠ ⊤} ⊆ eviDomain lam φ`
implies `eviDomain lam φ = closure {x | φ x ≠ ⊤}`. -/
theorem eviDomain_eq_closure_of_subset {lam : ℝ} {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hsub : {x | φ x ≠ ⊤} ⊆ eviDomain lam φ) :
    eviDomain lam φ = closure {x | φ x ≠ ⊤} :=
  Subset.antisymm eviDomain_subset_closure (closure_minimal hsub (isClosed_eviDomain lam hlsc))

private lemma tendsto_discrete_reg_factors (lam : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (fun τ : ℝ ↦ (1 + lam * τ) ^ (⌈t / τ⌉₊ - ⌈s / τ⌉₊)) (𝓝[>] 0)
      (𝓝 (Real.exp (lam * (t - s)))) ∧
    Tendsto (fun τ : ℝ ↦ 2 * τ * ∑ j ∈ Finset.range (⌈t / τ⌉₊ - ⌈s / τ⌉₊), (1 + lam * τ) ^ j)
      (𝓝[>] 0) (𝓝 (2 * ∫ r in 0..(t - s), Real.exp (lam * r))) := by
  have ht : 0 ≤ t := hs.trans hst.le
  have hMτ : Tendsto (fun τ : ℝ ↦ ((⌈t / τ⌉₊ - ⌈s / τ⌉₊ : ℕ) : ℝ) * τ) (𝓝[>] 0) (𝓝 (t - s)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hst) (half_pos hε))] with τ ⟨hτ0, hτ_lt⟩
    have hτ_ε : τ < ε / 2 := hτ_lt.trans_le (min_le_right _ _)
    have hs_low : s ≤ (⌈s / τ⌉₊ : ℝ) * τ := (div_le_iff₀ hτ0).1 (Nat.le_ceil _)
    have hs_high : (⌈s / τ⌉₊ : ℝ) * τ ≤ s + τ := by
      have := (Nat.ceil_lt_add_one (div_nonneg hs hτ0.le)).le
      rwa [div_add_one hτ0.ne', le_div_iff₀ hτ0] at this
    have ht_low : t ≤ (⌈t / τ⌉₊ : ℝ) * τ := (div_le_iff₀ hτ0).1 (Nat.le_ceil _)
    have ht_high : (⌈t / τ⌉₊ : ℝ) * τ ≤ t + τ := by
      have := (Nat.ceil_lt_add_one (div_nonneg ht hτ0.le)).le
      rwa [div_add_one hτ0.ne', le_div_iff₀ hτ0] at this
    have hle : ⌈s / τ⌉₊ ≤ ⌈t / τ⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right hst.le hτ0.le)
    rw [Real.dist_eq, Nat.cast_sub hle, sub_mul, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hpow : Tendsto (fun τ : ℝ ↦ (1 + lam * τ) ^ (⌈t / τ⌉₊ - ⌈s / τ⌉₊)) (𝓝[>] 0)
      (𝓝 (Real.exp (lam * (t - s)))) := by
    have hlog_deriv : HasDerivAt (fun x : ℝ ↦ Real.log (1 + lam * x)) lam 0 := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + lam * x) lam 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul lam).const_add 1
      simpa using hlin.log (by simp)
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ))
      (fun h : (0 : ℝ) ∈ Ioi 0 ↦ lt_irrefl (0 : ℝ) h)).1 hlog_deriv.hasDerivWithinAt
    have hexp_lim : Tendsto (fun τ : ℝ ↦
        Real.exp ((((⌈t / τ⌉₊ - ⌈s / τ⌉₊ : ℕ) : ℝ) * τ) *
          slope (fun x : ℝ ↦ Real.log (1 + lam * x)) 0 τ)) (𝓝[>] 0)
        (𝓝 (Real.exp ((t - s) * lam))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (hMτ.mul hslope)
    rw [mul_comm lam (t - s)]
    refine hexp_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (1 + |lam|)⁻¹ / 2)] with τ ⟨hτ0, hτ⟩
    have h1pos : 0 < 1 + lam * τ := by
      have hle1 : |lam| * ((1 + |lam|)⁻¹ / 2) ≤ 1 / 2 := by
        have : |lam| * (1 + |lam|)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith [abs_nonneg lam]
        linarith
      have hlt : |lam| * τ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hτ.le (abs_nonneg lam)).trans hle1
      have hneg : -(lam * τ) ≤ |lam| * τ :=
        (neg_le_abs (lam * τ)).trans_eq (by rw [abs_mul, abs_of_pos hτ0])
      linarith
    simp only [slope_def_field, mul_zero, add_zero, Real.log_one, sub_zero]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1pos]
    congr 1; field_simp
  refine ⟨hpow, ?_⟩
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp only [zero_mul, add_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, Real.exp_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact (hMτ.const_mul 2).congr fun τ ↦ by ring
  · have hint : ∫ r in 0..(t - s), Real.exp (lam * r) =
        (Real.exp (lam * (t - s)) - 1) / lam := by
      rw [intervalIntegral.integral_comp_mul_left (fun r ↦ Real.exp r) hlam, integral_exp,
        mul_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div]
    rw [hint]
    refine (((hpow.sub_const 1).div_const lam).const_mul 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ0 : 0 < τ)
    have hne1 : 1 + lam * τ ≠ 1 := by simp [hlam, hτ0.ne']
    rw [geom_sum_eq hne1, add_sub_cancel_left]; field_simp

private def cauchyModulus (lam A T a b : ℝ) : ℝ :=
  2 * A * Real.exp (8 * max (-lam) 0 * (T + a + b)) *
    Real.sqrt ((a + b) ^ 2 + (T + a + b) * (a + b))

private lemma cauchyModulus_mono {lam A T a₁ a₂ b₁ b₂ : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (ha₀ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb₀ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    cauchyModulus lam A T a₁ b₁ ≤ cauchyModulus lam A T a₂ b₂ := by
  dsimp only [cauchyModulus]
  have hμ : 0 ≤ max (-lam) 0 := le_max_right _ _
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity))
    (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (by positivity)
  have h1 : (a₁ + b₁) ^ 2 ≤ (a₂ + b₂) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (T + a₁ + b₁) * (a₁ + b₁) ≤ (T + a₂ + b₂) * (a₂ + b₂) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  linarith

private lemma tendsto_cauchyModulus_diag (lam A T : ℝ) :
    Tendsto (fun r : ℝ ↦ cauchyModulus lam A T r r) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (fun r : ℝ ↦ cauchyModulus lam A T r r) := by
    dsimp only [cauchyModulus]; fun_prop
  simpa [cauchyModulus] using hcont.tendsto 0

private lemma tendsto_cauchyModulus_left (lam A T : ℝ) :
    Tendsto (fun r : ℝ ↦ cauchyModulus lam A T r 0) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (fun r : ℝ ↦ cauchyModulus lam A T r 0) := by
    dsimp only [cauchyModulus]; fun_prop
  simpa [cauchyModulus] using hcont.tendsto 0

private lemma tendsto_cauchyModulus_right (lam A T a : ℝ) :
    Tendsto (fun b : ℝ ↦ cauchyModulus lam A T a b) (𝓝 0) (𝓝 (cauchyModulus lam A T a 0)) := by
  have hcont : Continuous (fun b : ℝ ↦ cauchyModulus lam A T a b) := by
    dsimp only [cauchyModulus]; fun_prop
  exact hcont.tendsto 0

private theorem tendstoUniformlyOn_and_mem_eviDomain_of_ne_top {lam : ℝ} {τ_star : ℝ≥0}
    {φ : X → EReal} (h : HasUniformPenalizedResolvent lam τ_star φ) {x₀ : X} (hx₀ : φ x₀ ≠ ⊤)
    {U : ℝ≥0 → ℕ → X} (hU0 : ∀ τ ∈ Ioo 0 τ_star, U τ 0 = x₀)
    (hU : ∀ τ ∈ Ioo 0 τ_star, ∀ n, U τ (n + 1) ∈ moreauYosidaResolvent φ τ (U τ n)) :
    x₀ ∈ eviDomain lam φ ∧
      ∀ T : ℝ, 0 ≤ T →
        TendstoUniformlyOn (fun τ t ↦ movementInterpolant τ (U τ) t)
          (fun t ↦ eviFlow lam φ t.toNNReal x₀) (𝓝[>] 0) (Icc 0 T) := by
  obtain ⟨τ₀, τ₁, M₀, E₀, hτ₀_pos, hτ₁_pos, hτ₁_lt, hEM, hM₀, hE₀, hstep, hdrop⟩ :=
    exists_ref_step_and_energy_bound h hx₀ hU0 hU
  set τ_seq : ℕ → ℝ≥0 := fun k ↦ τ₁ / (k + 1)
  have hτ_seq_mem (k : ℕ) : τ_seq k ∈ Ioc 0 τ₁ :=
    ⟨by positivity, div_le_self τ₁.2 (by exact_mod_cast Nat.succ_pos k)⟩
  have hτ_seq_anti : Antitone τ_seq := fun m n hmn ↦
    div_le_div_of_nonneg_left τ₁.2 (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hτ_seq_lim : Tendsto (fun k ↦ (τ_seq k : ℝ)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (τ₁ : ℝ)
    rw [mul_zero] at h1
    exact h1.congr fun k ↦ by
      simp only [τ_seq, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]; ring
  set A_T : ℝ → ℝ := fun T ↦ (E₀ - M₀) * (1 + Real.exp (8 / (τ₀ : ℝ) * (T + τ₁)))
  have hAT_nonneg (T : ℝ) : 0 ≤ A_T T := mul_nonneg hEM (by positivity)
  have hΦ_le {τ σ : ℝ≥0} (hτ : τ ∈ Ioc 0 τ₁) (hσ : σ ∈ Ioc 0 τ₁) {T t : ℝ} (ht : t ∈ Icc 0 T) :
      dist (movementInterpolant τ (U τ) t) (movementInterpolant σ (U σ) t) ^ 2 ≤
        cauchyModulus lam (A_T T) T τ σ := by
    have hτ_mem : τ ∈ Ioo 0 τ_star := ⟨hτ.1, hτ.2.trans_lt hτ₁_lt⟩
    have hσ_mem : σ ∈ Ioo 0 τ_star := ⟨hσ.1, hσ.2.trans_lt hτ₁_lt⟩
    exact dist_movementInterpolant_sq_le_of_forall_mem_moreauYosidaResolvent h.isProper
      (h.penalizedConvex hτ_mem.1 hτ_mem.2) (h.penalizedConvex hσ_mem.1 hσ_mem.2)
      hτ.1 hσ.1 (hstep hτ.2).2 (hstep hσ.2).2 hx₀ (hU0 τ hτ_mem) (hU0 σ hσ_mem)
      (hU τ hτ_mem) (hU σ hσ_mem) (hdrop hτ (ht.1.trans ht.2)) (hdrop hσ (ht.1.trans ht.2)) ht
  have hcauchy_seq {t : ℝ} (ht : 0 ≤ t) :
      CauchySeq (fun k ↦ movementInterpolant (τ_seq k) (U (τ_seq k)) t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := mem_atTop_sets.1 (((tendsto_cauchyModulus_diag lam (A_T t) t).comp
      hτ_seq_lim).eventually (gt_mem_nhds (sq_pos_of_pos hε)))
    refine ⟨N, fun k hk j hj ↦ ?_⟩
    have hsq := ((hΦ_le (hτ_seq_mem k) (hτ_seq_mem j) ⟨ht, le_rfl⟩).trans
      (cauchyModulus_mono (hAT_nonneg t) ht (τ_seq k).2 (NNReal.coe_le_coe.2 (hτ_seq_anti hk))
        (τ_seq j).2 (NNReal.coe_le_coe.2 (hτ_seq_anti hj)))).trans_lt (hN N le_rfl)
    nlinarith [dist_nonneg (x := movementInterpolant (τ_seq k) (U (τ_seq k)) t)
      (y := movementInterpolant (τ_seq j) (U (τ_seq j)) t)]
  choose u_pos hu_pos using fun t : {t : ℝ // 0 ≤ t} ↦
    cauchySeq_tendsto_of_complete (hcauchy_seq t.2)
  set u : ℝ → X := fun t ↦ if ht : 0 ≤ t then u_pos ⟨t, ht⟩ else x₀
  have hu_seq {t : ℝ} (ht : 0 ≤ t) :
      Tendsto (fun k ↦ movementInterpolant (τ_seq k) (U (τ_seq k)) t) atTop (𝓝 (u t)) := by
    simp only [u, ht, ↓reduceDIte]; exact hu_pos ⟨t, ht⟩
  have hu_zero : u 0 = x₀ := by
    refine tendsto_nhds_unique (hu_seq le_rfl) ?_
    have heq : (fun k ↦ movementInterpolant (τ_seq k) (U (τ_seq k)) 0) = fun _ ↦ x₀ := by
      ext k; have hk := hτ_seq_mem k
      rw [movementInterpolant_zero, hU0 (τ_seq k) ⟨hk.1, hk.2.trans_lt hτ₁_lt⟩]
    exact heq ▸ tendsto_const_nhds
  have hunif_u (T : ℝ) (hT : 0 ≤ T) :
      TendstoUniformlyOn (fun τ t ↦ movementInterpolant τ (U τ) t) u (𝓝[>] 0) (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hΦ_τ : Tendsto (fun τ : ℝ≥0 ↦ cauchyModulus lam (A_T T) T τ 0) (𝓝[>] 0) (𝓝 0) :=
      ((tendsto_cauchyModulus_left lam (A_T T) T).comp
        (NNReal.tendsto_coe.2 tendsto_id)).mono_left nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsGT hτ₁_pos, hΦ_τ.eventually (gt_mem_nhds (sq_pos_of_pos hε))]
      with τ hτ_in hΦ_lt t ht
    have hdist_sq : dist (movementInterpolant τ (U τ) t) (u t) ^ 2 ≤
        cauchyModulus lam (A_T T) T τ 0 :=
      le_of_tendsto_of_tendsto ((tendsto_const_nhds.dist (hu_seq ht.1)).pow 2)
        ((tendsto_cauchyModulus_right lam (A_T T) T τ).comp hτ_seq_lim)
        (Eventually.of_forall fun k ↦ hΦ_le ⟨hτ_in.1, hτ_in.2.le⟩ (hτ_seq_mem k) ht)
    rw [dist_comm]
    have hlt := hdist_sq.trans_lt hΦ_lt
    nlinarith [dist_nonneg (x := movementInterpolant τ (U τ) t) (y := u t)]
  have hcont_u : ContinuousOn u (Ici 0) := by
    refine continuousOn_of_dist_sq_le hEM (NNReal.coe_pos.2 hτ₀_pos) fun s t hs hst ↦ ?_
    set g : ℝ → ℝ := fun r ↦ 2 * (t - s + r) * (E₀ - M₀) * (1 + Real.exp (8 * (t + r) / τ₀))
    have hg0 : g 0 = 2 * (t - s) * (E₀ - M₀) * (1 + Real.exp (8 * t / τ₀)) := by simp [g]
    have hlim_rhs : Tendsto (fun k ↦ g (τ_seq k)) atTop (𝓝 (g 0)) :=
      ((by dsimp [g]; fun_prop : Continuous g).tendsto 0).comp hτ_seq_lim
    rw [← hg0]
    refine le_of_tendsto_of_tendsto (((hu_seq hs).dist (hu_seq (hs.trans hst))).pow 2) hlim_rhs
      (Eventually.of_forall fun k ↦ ?_)
    have hk := hτ_seq_mem k
    have hk_mem : τ_seq k ∈ Ioo 0 τ_star := ⟨hk.1, hk.2.trans_lt hτ₁_lt⟩
    have hed := edist_ceil_sq_le_of_forall_mem_moreauYosidaResolvent (hU (τ_seq k) hk_mem) hk.1
      (hstep hk.2).1 (hU0 (τ_seq k) hk_mem ▸ hM₀) (hU0 (τ_seq k) hk_mem ▸ hE₀) hs hst
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hed
    simpa [movementInterpolant_def, g] using hed
  have hreg_u : ∀ y, φ y ≠ ⊤ → ∀ s t : ℝ, 0 ≤ s → s < t →
      φ (u t) ≤ φ y + (((dist (u s) y ^ 2 - Real.exp (lam * (t - s)) * dist (u t) y ^ 2) /
        (2 * ∫ r in 0..(t - s), Real.exp (lam * r)) : ℝ) : EReal) := by
    intro y hy s t hs hst
    set b := (φ y).toReal
    have hb : φ y = (b : EReal) := (EReal.coe_toReal hy (h.isProper.ne_bot y)).symm
    rw [hb, ← EReal.coe_add]
    by_contra! hgt
    obtain ⟨r, hbr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
    obtain ⟨hpow_f, hsum_f⟩ := tendsto_discrete_reg_factors lam hs hst
    have hτ_pos_lim : Tendsto (fun k ↦ (τ_seq k : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_seq_lim
        (Eventually.of_forall fun k ↦ NNReal.coe_pos.2 (hτ_seq_mem k).1)
    have hden_ne : 2 * (∫ q in 0..(t - s), Real.exp (lam * q)) ≠ 0 :=
      (mul_pos two_pos (integral_exp_mul_pos lam (sub_pos.2 hst))).ne'
    have hrhs_lim : Tendsto (fun k ↦ b +
        (dist (movementInterpolant (τ_seq k) (U (τ_seq k)) s) y ^ 2 -
          (1 + lam * τ_seq k) ^ (⌈t / τ_seq k⌉₊ - ⌈s / τ_seq k⌉₊) *
            dist (movementInterpolant (τ_seq k) (U (τ_seq k)) t) y ^ 2) /
          (2 * τ_seq k * ∑ j ∈ Finset.range (⌈t / τ_seq k⌉₊ - ⌈s / τ_seq k⌉₊),
            (1 + lam * τ_seq k) ^ j))
        atTop (𝓝 (b + (dist (u s) y ^ 2 - Real.exp (lam * (t - s)) * dist (u t) y ^ 2) /
          (2 * ∫ q in 0..(t - s), Real.exp (lam * q)))) :=
      tendsto_const_nhds.add <| Tendsto.div
        ((((hu_seq hs).dist tendsto_const_nhds).pow 2).sub
          ((hpow_f.comp hτ_pos_lim).mul
            (((hu_seq (hs.trans hst.le)).dist tendsto_const_nhds).pow 2)))
        (hsum_f.comp hτ_pos_lim) hden_ne
    have hev_φ := (hu_seq (hs.trans hst.le)).eventually
      ((h.lowerSemicontinuous.isOpen_preimage _).mem_nhds hr)
    have hev_small := hτ_seq_lim.eventually (gt_mem_nhds (sub_pos.2 hst))
    refine not_le_of_gt (EReal.coe_lt_coe_iff.1 hbr)
      (ge_of_tendsto hrhs_lim ((hev_φ.and hev_small).mono fun k ⟨hφk, hτk_lt⟩ ↦ ?_))
    have hk := hτ_seq_mem k
    have hk_mem : τ_seq k ∈ Ioo 0 τ_star := ⟨hk.1, hk.2.trans_lt hτ₁_lt⟩
    have hk_pos : (0 : ℝ) < τ_seq k := NNReal.coe_pos.2 hk.1
    have hn_lt_N : ⌈s / τ_seq k⌉₊ < ⌈t / τ_seq k⌉₊ := by
      have hs_up : (⌈s / τ_seq k⌉₊ : ℝ) * τ_seq k < s + τ_seq k := by
        have := Nat.ceil_lt_add_one (div_nonneg hs hk_pos.le)
        rwa [div_add_one hk_pos.ne', lt_div_iff₀ hk_pos] at this
      have ht_lo : t ≤ (⌈t / τ_seq k⌉₊ : ℝ) * τ_seq k := (div_le_iff₀ hk_pos).1 (Nat.le_ceil _)
      exact Nat.cast_lt.1 (lt_of_mul_lt_mul_right (by linarith) hk_pos.le)
    have hmτ : 0 ≤ 1 + lam * τ_seq k := by
      have := (hstep hk.2).2
      have hneg : -(lam * τ_seq k) ≤ |lam| * τ_seq k :=
        (neg_le_abs _).trans_eq (by rw [abs_mul, abs_of_pos hk_pos])
      linarith
    have hdisc := (h.penalizedConvex hk_mem.1 hk_mem.2).apply_le hk.1 hmτ
      (U := fun j ↦ U (τ_seq k) (⌈s / τ_seq k⌉₊ + j))
      (fun j ↦ by rw [← Nat.add_assoc]; exact hU (τ_seq k) hk_mem _)
      hy (Nat.sub_pos_of_lt hn_lt_N)
    rw [Nat.add_zero, Nat.add_sub_of_le hn_lt_N.le] at hdisc
    rw [movementInterpolant_def] at hφk
    rw [movementInterpolant_def, movementInterpolant_def]
    have hk_comb := (mem_Ioi.1 hφk).le.trans hdisc
    rw [hb, ← EReal.coe_add, EReal.coe_le_coe_iff] at hk_comb; exact hk_comb
  have hu_sol : IsEVISolution lam φ u :=
    isEVISolution_of_apply_le h.lowerSemicontinuous hcont_u ⟨x₀, hx₀⟩
      (fun t _ ↦ h.isProper.ne_bot (u t)) hreg_u
  refine ⟨mem_eviDomain.2 ⟨u, hu_sol, hu_zero⟩, fun T hT ↦ (hunif_u T hT).congr_right fun t ht ↦ ?_⟩
  have heq := hu_sol.eviFlow_eq h.lowerSemicontinuous t.toNNReal
  rw [hu_zero, Real.coe_toNNReal t ht.1] at heq; exact heq.symm

/-- **Ambrosio–Gigli–Savaré uniform minimizing-movement convergence.** -/
theorem HasUniformPenalizedResolvent.tendstoUniformlyOn_movementInterpolant {lam : ℝ}
    {τ_star : ℝ≥0} {φ : X → EReal} (h : HasUniformPenalizedResolvent lam τ_star φ) {x₀ : X}
    (hx₀ : φ x₀ ≠ ⊤) {U : ℝ≥0 → ℕ → X} (hU0 : ∀ τ ∈ Ioo 0 τ_star, U τ 0 = x₀)
    (hU : ∀ τ ∈ Ioo 0 τ_star, ∀ n, U τ (n + 1) ∈ moreauYosidaResolvent φ τ (U τ n)) {T : ℝ}
    (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun τ t ↦ movementInterpolant τ (U τ) t)
      (fun t ↦ eviFlow lam φ t.toNNReal x₀) (𝓝[>] 0) (Icc 0 T) :=
  (tendstoUniformlyOn_and_mem_eviDomain_of_ne_top h hx₀ hU0 hU).2 T hT

/-- **Ambrosio–Gigli–Savaré `EVI_lam` generation theorem.** -/
theorem HasUniformPenalizedResolvent.eviDomain_eq_closure {lam : ℝ} {τ_star : ℝ≥0}
    {φ : X → EReal} (h : HasUniformPenalizedResolvent lam τ_star φ) :
    eviDomain lam φ = closure {x | φ x ≠ ⊤} := by
  refine eviDomain_eq_closure_of_subset h.lowerSemicontinuous fun x₀ hx₀ ↦ ?_
  have hchain : ∀ τ : ℝ≥0, ∃ u : ℕ → X, τ ∈ Ioo 0 τ_star →
      u 0 = x₀ ∧ ∀ n, u (n + 1) ∈ moreauYosidaResolvent φ τ (u n) := fun τ ↦ by
    classical
    by_cases hτ : τ ∈ Ioo 0 τ_star
    · obtain ⟨u, hu0, hu⟩ := h.exists_forall_mem_moreauYosidaResolvent hτ.1 hτ.2
        (subset_closure hx₀)
      exact ⟨u, fun _ ↦ ⟨hu0, hu⟩⟩
    · exact ⟨fun _ ↦ x₀, fun hτ' ↦ (hτ hτ').elim⟩
  choose U hU using hchain
  exact (tendstoUniformlyOn_and_mem_eviDomain_of_ne_top h hx₀
    (fun τ hτ ↦ (hU τ hτ).1) (fun τ hτ ↦ (hU τ hτ).2)).1

/-- Under `HasUniformPenalizedResolvent`, every `x₀ ∈ closure {x | φ x ≠ ⊤}` admits a unique
`EVI_lam` solution on `Ici 0`. -/
theorem HasUniformPenalizedResolvent.exists_isEVISolution_and_eqOn {lam : ℝ} {τ_star : ℝ≥0}
    {φ : X → EReal} (h : HasUniformPenalizedResolvent lam τ_star φ) {x₀ : X}
    (hx₀ : x₀ ∈ closure {x | φ x ≠ ⊤}) :
    ∃ u : ℝ → X, IsEVISolution lam φ u ∧ u 0 = x₀ ∧
      ∀ v : ℝ → X, IsEVISolution lam φ v → v 0 = x₀ → EqOn v u (Ici 0) := by
  have hx₀' : x₀ ∈ eviDomain lam φ := h.eviDomain_eq_closure ▸ hx₀
  exact ⟨fun t ↦ eviFlow lam φ t.toNNReal x₀, isEVISolution_eviFlow hx₀', by simp,
    fun v hv hv0 ↦ hv.eqOn (isEVISolution_eviFlow hx₀') h.lowerSemicontinuous (by simp [hv0])⟩

/-- **Global `EVI_lam` generation on Hadamard spaces.** -/
theorem GeodesicallyConvex.eviDomain_eq_closure [IsCATZeroSpace X] {lam : ℝ} {τ_star : ℝ≥0}
    {φ : X → EReal} (hconv : GeodesicallyConvex lam φ) (hφ : IsProper φ)
    (hlsc : LowerSemicontinuous φ) (hτ_star : 0 < τ_star)
    (hres : ∀ τ ∈ Ioo 0 τ_star, ∀ x ∈ closure {z | φ z ≠ ⊤},
      (moreauYosidaResolvent φ τ x).Nonempty) :
    eviDomain lam φ = closure {x | φ x ≠ ⊤} :=
  (hconv.hasUniformPenalizedResolvent hτ_star hφ hlsc hres).eviDomain_eq_closure

end AGSGeneration

end TauCeti

end

end
