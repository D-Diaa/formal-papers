module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollisionBounds
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannTransportChar

import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Renormalized Boltzmann Analytical Tools

Supporting analytical results for passing to the renormalized Boltzmann equation along
characteristics: one-dimensional mild equality from subsolution and exponential supersolution
inequalities, the renormalized chain rule along nonnegative indefinite integrals, strong $L^1$
continuity of Galilean phase-space shifts, nonnegativity of entropy dissipation, joint
measurability of collision operators, and local integrability of $Q^\pm(f, f) / (1 + f)$ from
second-moment and entropy-dissipation bounds.

## Main declarations

- **Characteristic calculus**: `MeasureTheory.characteristic_mild_eq_of_sub_super`,
  `MeasureTheory.integral_derivWithin_comp_of_eq_add_integral_nonneg`.
- **Phase-space shear continuity**: `MeasureTheory.tendsto_L1_phaseShear_shift`,
  `MeasureTheory.tendsto_L1_phaseShear_of_dispersive_tendsto`.
- **Entropy dissipation, measurability & local integrability**:
  `MeasureTheory.phaseBoltzmannEntropyDissipation_nonneg`,
  `MeasureTheory.measurable_boltzmannGainOp_param`,
  `MeasureTheory.boltzmann_gain_loss_local_integrable_of_dissip`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Section 1: One-Dimensional Characteristic Mild Equality and Chain Rule -/

section CharacteristicCalculus

/-- If $g, \ell, u\ell$ are interval-integrable on $[a, b]$ with $\ell \ge 0$ on $[a, b]$, and $u$
satisfies both the mild subsolution inequality on $[a, b] \setminus N$ (for a null set $N$ with
$a \notin N$) and the exponential-integrating-factor supersolution inequality on
$[a, b] \setminus N$, then $u$ satisfies the exact mild integral equation on
$[a, b] \setminus N$. -/
theorem characteristic_mild_eq_of_sub_super {a b : ℝ} (hab : a ≤ b) {u g ℓ : ℝ → ℝ}
    {N : Set ℝ} (hN : volume N = 0) (haN : a ∉ N)
    (hℓ_nn : ∀ s ∈ Set.Icc a b, 0 ≤ ℓ s)
    (hg_int : IntervalIntegrable g volume a b) (hℓ_int : IntervalIntegrable ℓ volume a b)
    (huℓ_int : IntervalIntegrable (fun s ↦ u s * ℓ s) volume a b)
    (hsub : ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, t₁ ∉ N → t₂ ∉ N → t₁ ≤ t₂ →
      u t₂ - u t₁ ≤ ∫ s in t₁..t₂, (g s - u s * ℓ s))
    (hsuper : ∀ t ∈ Set.Icc a b, t ∉ N →
      u a * Real.exp (-(∫ r in a..t, ℓ r)) +
        ∫ s in a..t, g s * Real.exp (-(∫ r in s..t, ℓ r)) ≤ u t) :
    ∀ t ∈ Set.Icc a b, t ∉ N → u t = u a + ∫ s in a..t, (g s - u s * ℓ s) := by
  let q : ℝ → ℝ := fun s ↦ g s - u s * ℓ s
  have hq_int : IntervalIntegrable q volume a b := hg_int.sub huℓ_int
  let uTilde : ℝ → ℝ := fun t ↦ u a + ∫ s in a..t, q s
  let w : ℝ → ℝ := fun t ↦ u t - uTilde t
  have huTilde_cont : ContinuousOn uTilde (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.add
      (Set.uIcc_of_le hab ▸ intervalIntegral.continuousOn_primitive_interval' hq_int
        Set.left_mem_uIcc)
  have huTilde_ℓ : IntervalIntegrable (fun s ↦ uTilde s * ℓ s) volume a b :=
    hℓ_int.continuousOn_mul huTilde_cont
  have hwℓ_int : IntervalIntegrable (fun s ↦ w s * ℓ s) volume a b :=
    (huℓ_int.sub huTilde_ℓ).congr fun s _ ↦ by
      dsimp only [w]; ring
  have hw_anti : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      s ∉ N → t ∉ N → s ≤ t → w t ≤ w s := by
    intro s hs t ht hsN htN hst
    have hsu : s ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
    have htu : t ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
    have hq_as : IntervalIntegrable q volume a s :=
      hq_int.mono_set (Set.uIcc_subset_uIcc_left hsu)
    have hq_st : IntervalIntegrable q volume s t :=
      hq_int.mono_set (Set.uIcc_subset_uIcc hsu htu)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hq_as hq_st
    have hle := hsub s hs t ht hsN htN hst
    dsimp only [w, uTilde, q] at hle ⊢
    linarith
  intro t ht htN
  have htu : t ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
  have hsub_at : Set.uIcc a t ⊆ Set.uIcc a b := Set.uIcc_subset_uIcc_left htu
  have hg_at : IntervalIntegrable g volume a t := hg_int.mono_set hsub_at
  have hℓ_at : IntervalIntegrable ℓ volume a t := hℓ_int.mono_set hsub_at
  have huTilde_ℓ_at : IntervalIntegrable (fun s ↦ uTilde s * ℓ s) volume a t :=
    huTilde_ℓ.mono_set hsub_at
  have hwℓ_at : IntervalIntegrable (fun s ↦ w s * ℓ s) volume a t :=
    hwℓ_int.mono_set hsub_at
  have hw_nonpos : w t ≤ 0 := by
    have hwa : w a = 0 := by simp [w, uTilde]
    have hle := hw_anti a (Set.left_mem_Icc.mpr hab) t ht haN htN ht.1
    linarith
  have hmild_uTilde := exp_neg_integral_mild_eq ht.1 (hg_at.sub hwℓ_at) hℓ_at huTilde_ℓ_at
    (u := uTilde) (fun r _ ↦ by
      have hua : uTilde a = u a := by simp [uTilde]
      rw [hua]
      dsimp only [uTilde, q]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [w]; ring)
  have hua : uTilde a = u a := by simp [uTilde]
  rw [hua] at hmild_uTilde
  let E : ℝ → ℝ := fun s ↦ Real.exp (-(∫ r in s..t, ℓ r))
  have hW_cont : ContinuousOn (fun s ↦ ∫ r in a..s, ℓ r) (Set.Icc a t) :=
    Set.uIcc_of_le ht.1 ▸
      intervalIntegral.continuousOn_primitive_interval' hℓ_at Set.left_mem_uIcc
  have hE_eq : ∀ s ∈ Set.Icc a t,
      E s = Real.exp ((∫ r in a..s, ℓ r) - ∫ r in a..t, ℓ r) :=
    fun s hs ↦ by
      have hsu : s ∈ Set.uIcc a t := by rwa [Set.uIcc_of_le ht.1]
      dsimp only [E]; congr 1
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hℓ_at.mono_set (Set.uIcc_subset_uIcc_left hsu))
        (hℓ_at.mono_set (Set.uIcc_subset_uIcc_right hsu))
      linarith
  have hE_cont : ContinuousOn E (Set.uIcc a t) := by
    rw [Set.uIcc_of_le ht.1]
    exact (Real.continuous_exp.comp_continuousOn (hW_cont.sub continuousOn_const)).congr hE_eq
  have hgE_int : IntervalIntegrable (fun s ↦ g s * E s) volume a t := by
    simpa only [mul_comm] using hg_at.continuousOn_mul hE_cont
  have hwℓE_int : IntervalIntegrable (fun s ↦ w s * ℓ s * E s) volume a t := by
    simpa only [mul_comm] using hwℓ_at.continuousOn_mul hE_cont
  have hℓE_int : IntervalIntegrable (fun s ↦ ℓ s * E s) volume a t := by
    simpa only [mul_comm] using hℓ_at.continuousOn_mul hE_cont
  have hsplit : (∫ s in a..t, (g s - w s * ℓ s) * E s) =
      (∫ s in a..t, g s * E s) - ∫ s in a..t, w s * ℓ s * E s := by
    rw [← intervalIntegral.integral_sub hgE_int hwℓE_int]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hmild_one := exp_neg_integral_mild_eq ht.1 hℓ_at hℓ_at
    (by simpa only [one_mul] using hℓ_at) (u := fun _ ↦ (1 : ℝ)) (fun r _ ↦ by simp)
  have hℓE_val : (∫ s in a..t, ℓ s * E s) = 1 - Real.exp (-(∫ r in a..t, ℓ r)) := by
    dsimp only [E]
    linarith [hmild_one]
  have hw_int_ge :
      w t * (1 - Real.exp (-(∫ r in a..t, ℓ r))) ≤ ∫ s in a..t, w s * ℓ s * E s := by
    rw [← hℓE_val, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    have hnotN : ∀ᵐ s ∂volume.restrict (Set.Ioc a t), s ∉ N :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hN)
    refine integral_mono_ae (hℓE_int.const_mul (w t)).1 hwℓE_int.1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hnotN] with s hs hsN
    have hs_Icc : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hws : w t ≤ w s := hw_anti s hs_Icc t ht hsN htN hs.2
    have hℓE_nn : 0 ≤ ℓ s * E s := mul_nonneg (hℓ_nn s hs_Icc) (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_right hws hℓE_nn
    linarith
  have hsup := hsuper t ht htN
  have hEA_pos : 0 < Real.exp (-(∫ r in a..t, ℓ r)) := Real.exp_pos _
  have hprod_nonneg : 0 ≤ w t * Real.exp (-(∫ r in a..t, ℓ r)) := by
    dsimp only [E] at hsplit hw_int_ge
    rw [hsplit] at hmild_uTilde
    dsimp only [w] at hmild_uTilde hw_int_ge ⊢
    linarith
  have hwt_nonneg : 0 ≤ w t := nonneg_of_mul_nonneg_left hprod_nonneg hEA_pos
  have hwt_zero : w t = 0 := le_antisymm hw_nonpos hwt_nonneg
  dsimp only [w, uTilde, q] at hwt_zero
  linarith

/-- One-dimensional absolutely continuous chain rule for an admissible DiPerna–Lions renormalizer
$\beta \in C^1([0, \infty))$ composed with a nonnegative indefinite integral $u(t) = u(a) +
\int_a^t q(s)\,ds$. -/
theorem integral_derivWithin_comp_of_eq_add_integral_nonneg {a b : ℝ} (hab : a ≤ b)
    {β u q : ℝ → ℝ} (hβ : IsAdmissibleRenormalizer β)
    (hq : IntervalIntegrable q volume a b)
    (hu : ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, q s)
    (hu_nn : ∀ t ∈ Set.Icc a b, 0 ≤ u t) :
    β (u b) - β (u a) = ∫ s in a..b, derivWithin β (Set.Ici 0) (u s) * q s := by
  obtain ⟨C, _, hC⟩ := hβ.exists_derivWithin_bound
  have hβ'_bdd : ∀ s : ℝ, 0 ≤ s → |derivWithin β (Set.Ici 0) s| ≤ C := fun s hs ↦ by
    nlinarith [hC s hs, abs_nonneg (derivWithin β (Set.Ici 0) s)]
  have hβ_cont : ContinuousOn β (Set.Ici 0) := hβ.contDiffOn.continuousOn
  have hβ'_cont : ContinuousOn (derivWithin β (Set.Ici 0)) (Set.Ici 0) :=
    hβ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hβ_Ioi : ContDiffOn ℝ 1 β (Set.Ioi 0) := hβ.contDiffOn.mono Set.Ioi_subset_Ici_self
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    (continuousOn_const.add (Set.uIcc_of_le hab ▸
      intervalIntegral.continuousOn_primitive_interval' hq Set.left_mem_uIcc)).congr hu
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hshift_tend : ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun n ↦ x + ε n) atTop (𝓝[Set.Ici 0] x) :=
    fun x hx ↦ tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [add_zero] using tendsto_const_nhds.add hε_lim)
      (Eventually.of_forall fun n ↦ by change 0 ≤ x + ε n; linarith [hε_pos n])
  have h_eq : ∀ n : ℕ, β (u b + ε n) - β (u a + ε n) =
      ∫ s in a..b, derivWithin β (Set.Ici 0) (u s + ε n) * q s := fun n ↦ by
    have hpos := integral_deriv_comp_of_eq_add_integral_pos hab hq (u := fun t ↦ u t + ε n)
      (fun t ht ↦ by rw [hu t ht]; ring)
      (fun t ht ↦ by linarith [hu_nn t ht, hε_pos n]) hβ_Ioi
    rw [hpos]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    have hpos_s : u s + ε n ∈ Set.Ioi (0 : ℝ) := by
      change 0 < u s + ε n; linarith [hu_nn s hs, hε_pos n]
    have hmem : Set.Ici (0 : ℝ) ∈ 𝓝 (u s + ε n) :=
      mem_of_superset (isOpen_Ioi.mem_nhds hpos_s) Set.Ioi_subset_Ici_self
    rw [derivWithin_of_mem_nhds hmem]
  have hLHS : Tendsto (fun n ↦ β (u b + ε n) - β (u a + ε n))
      atTop (𝓝 (β (u b) - β (u a))) :=
    ((hβ_cont (u b) (hu_nn b (Set.right_mem_Icc.mpr hab))).tendsto.comp
      (hshift_tend (u b) (hu_nn b (Set.right_mem_Icc.mpr hab)))).sub
      ((hβ_cont (u a) (hu_nn a (Set.left_mem_Icc.mpr hab))).tendsto.comp
        (hshift_tend (u a) (hu_nn a (Set.left_mem_Icc.mpr hab))))
  have hRHS : Tendsto (fun n ↦ ∫ s in a..b, derivWithin β (Set.Ici 0) (u s + ε n) * q s)
      atTop (𝓝 (∫ s in a..b, derivWithin β (Set.Ici 0) (u s) * q s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ C * |q s|) ?_ ?_ (hq.abs.const_mul C) ?_
    · refine Eventually.of_forall fun n ↦ ?_
      have hcont_n : ContinuousOn (fun s ↦ derivWithin β (Set.Ici 0) (u s + ε n))
          (Set.uIoc a b) :=
        (hβ'_cont.comp (hu_cont.add continuousOn_const) fun s hs ↦ by
          change 0 ≤ u s + ε n; linarith [hu_nn s hs, hε_pos n]).mono
          (by rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self)
      have hq_m : AEStronglyMeasurable q (volume.restrict (Set.uIoc a b)) := by
        rw [Set.uIoc_of_le hab]
        exact hq.1.aestronglyMeasurable
      exact (hcont_n.aestronglyMeasurable measurableSet_uIoc).mul hq_m
    · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun s hs ↦ ?_
      rw [Set.uIoc_of_le hab] at hs
      have hs_Icc : s ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hβ'_bdd (u s + ε n) (by linarith [hu_nn s hs_Icc, hε_pos n])) (abs_nonneg _)
    · refine Eventually.of_forall fun s hs ↦ ?_
      rw [Set.uIoc_of_le hab] at hs
      have hs_nn : 0 ≤ u s := hu_nn s (Set.Ioc_subset_Icc_self hs)
      exact ((hβ'_cont (u s) hs_nn).tendsto.comp (hshift_tend (u s) hs_nn)).mul
        tendsto_const_nhds
  exact tendsto_nhds_unique (hLHS.congr h_eq) hRHS

end CharacteristicCalculus

/-! ### Section 2: Strong $L^1$ Continuity of Phase-Space Shear -/

section PhaseShearContinuity

/-- Strong $L^1$ continuity of the Galilean phase-space shear $(x, v) \mapsto (x + h v, v)$ as
$h \to 0$ for any integrable $g \in L^1(\mathbb{R}^d \times \mathbb{R}^d)$. -/
theorem tendsto_L1_phaseShear_shift {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Integrable g volume) :
    Tendsto (fun h : ℝ ↦
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |g (p.1 + h • p.2, p.2) - g p|) (𝓝 0) (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨φ, hφ_supp, hφ_dist, hφ_cont, _⟩ :=
    hg.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 3 by linarith)
  have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  obtain ⟨M₀, hM₀⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  let M : ℝ := max M₀ 0
  have hM_le : ∀ p : E × E, |φ p| ≤ M := fun p ↦ by
    simpa only [Real.norm_eq_abs] using (hM₀ p).trans (le_max_left _ _)
  obtain ⟨R, hR⟩ := hφ_supp.isBounded.subset_closedBall (0 : E × E)
  let R' : ℝ := max R 1
  have hvanish : ∀ h : ℝ, |h| ≤ 1 → ∀ p : E × E,
      2 * R' < ‖p.1‖ ∨ R' < ‖p.2‖ → φ (p.1 + h • p.2, p.2) = 0 ∧ φ p = 0 := by
    intro h hh p hp
    have hout : ∀ q : E × E, R' < ‖q.1‖ ∨ R' < ‖q.2‖ → φ q = 0 := fun q hq ↦ by
      by_contra hne
      have hmem : q ∈ Metric.closedBall (0 : E × E) R := hR (subset_tsupport φ hne)
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
      have h1 : ‖q.1‖ ≤ R' := (le_max_left _ _).trans (hmem.trans (le_max_left _ _))
      have h2 : ‖q.2‖ ≤ R' := (le_max_right _ _).trans (hmem.trans (le_max_left _ _))
      rcases hq with hq | hq <;> linarith
    refine ⟨hout (p.1 + h • p.2, p.2) ?_, hout p ?_⟩
    · rcases hp with h1 | h2
      · by_cases hv : R' < ‖p.2‖
        · exact Or.inr hv
        · left
          have hv' : ‖p.2‖ ≤ R' := not_lt.mp hv
          have hsub := norm_sub_le (p.1 + h • p.2) (h • p.2)
          rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] at hsub
          have hmul : |h| * ‖p.2‖ ≤ R' := by nlinarith [norm_nonneg p.2, abs_nonneg h]
          linarith
      · exact Or.inr h2
    · rcases hp with h1 | h2
      · exact Or.inl (by linarith [le_max_right R 1])
      · exact Or.inr h2
  let S : Set (E × E) := Metric.closedBall (0 : E) (2 * R') ×ˢ Metric.closedBall (0 : E) R'
  have hS_meas : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
  have hS_fin : volume S < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
  have hφ_tend : Tendsto
      (fun h : ℝ ↦ ∫ p : E × E, |φ (p.1 + h • p.2, p.2) - φ p|) (𝓝 0) (𝓝 0) := by
    have hgoal :
        Tendsto (fun h : ℝ ↦ ∫ p : E × E, |φ (p.1 + h • p.2, p.2) - φ p|) (𝓝 0)
          (𝓝 (∫ _p : E × E, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p ↦ Set.indicator S (fun _ ↦ 2 * M) p) ?_ ?_
        ((integrableOn_const hS_fin.ne).integrable_indicator hS_meas) ?_
      · exact Eventually.of_forall fun h ↦
          (by fun_prop : Continuous (fun p : E × E ↦
            |φ (p.1 + h • p.2, p.2) - φ p|)).aestronglyMeasurable
      · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with h hh
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hh
        refine Eventually.of_forall fun p ↦ ?_
        rw [Real.norm_eq_abs, abs_abs]
        by_cases hp : p ∈ S
        · simp only [Set.indicator_of_mem hp]
          exact (abs_sub _ _).trans (by linarith [hM_le (p.1 + h • p.2, p.2), hM_le p])
        · simp only [Set.indicator_of_notMem hp]
          have hout : 2 * R' < ‖p.1‖ ∨ R' < ‖p.2‖ := by
            by_contra hall; push Not at hall
            exact hp ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hall.1,
              by simpa [Metric.mem_closedBall, dist_zero_right] using hall.2⟩
          obtain ⟨h1, h2⟩ := hvanish h hh p hout
          rw [h1, h2, sub_self, abs_zero]
      · refine Eventually.of_forall fun p ↦ ?_
        have hcont : Continuous (fun h : ℝ ↦ |φ (p.1 + h • p.2, p.2) - φ p|) := by fun_prop
        simpa only [zero_smul, add_zero, Prod.mk.eta, sub_self, abs_zero] using hcont.tendsto 0
    rwa [integral_zero] at hgoal
  filter_upwards [(Metric.tendsto_nhds.mp hφ_tend) (ε / 3) (by linarith)] with h hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hh ⊢
  have h1 : Integrable (fun p : E × E ↦
      |g (p.1 + h • p.2, p.2) - φ (p.1 + h • p.2, p.2)|) volume :=
    (integrable_phaseShear_iff h (fun p ↦ |g p - φ p|)).mpr (hg.sub hφ_int).norm
  have h2 : Integrable (fun p : E × E ↦ |φ (p.1 + h • p.2, p.2) - φ p|) volume :=
    (((integrable_phaseShear_iff h φ).mpr hφ_int).sub hφ_int).norm
  have h3 : Integrable (fun p : E × E ↦ |φ p - g p|) volume := (hφ_int.sub hg).norm
  have hsh_eq : (∫ p : E × E, |g (p.1 + h • p.2, p.2) - φ (p.1 + h • p.2, p.2)|) =
      ∫ p : E × E, |g p - φ p| :=
    integral_phaseShear_eq h (fun p ↦ |g p - φ p|)
  have hsymm : (∫ p : E × E, |φ p - g p|) = ∫ p : E × E, |g p - φ p| := by
    congr 1; ext p; exact abs_sub_comm _ _
  have htri : Integrable (fun p : E × E ↦ |g (p.1 + h • p.2, p.2) - g p|) volume :=
    (((integrable_phaseShear_iff h g).mpr hg).sub hg).norm
  have h12 : Integrable (fun p : E × E ↦
      |g (p.1 + h • p.2, p.2) - φ (p.1 + h • p.2, p.2)| +
        |φ (p.1 + h • p.2, p.2) - φ p|) volume := h1.add h2
  have hle : (∫ p : E × E, |g (p.1 + h • p.2, p.2) - g p|) ≤
      (∫ p : E × E, |g (p.1 + h • p.2, p.2) - φ (p.1 + h • p.2, p.2)|) +
      (∫ p : E × E, |φ (p.1 + h • p.2, p.2) - φ p|) +
      (∫ p : E × E, |φ p - g p|) := by
    calc (∫ p : E × E, |g (p.1 + h • p.2, p.2) - g p|)
        ≤ ∫ p : E × E, ((|g (p.1 + h • p.2, p.2) - φ (p.1 + h • p.2, p.2)| +
            |φ (p.1 + h • p.2, p.2) - φ p|) + |φ p - g p|) :=
          integral_mono htri (h12.add h3) fun p ↦ by
            have := abs_sub_le (g (p.1 + h • p.2, p.2)) (φ (p.1 + h • p.2, p.2)) (g p)
            have := abs_sub_le (φ (p.1 + h • p.2, p.2)) (φ p) (g p)
            linarith
      _ = _ := by rw [integral_add h12 h3, integral_add h1 h2]
  simp only [Real.norm_eq_abs] at hφ_dist
  linarith

/-- Joint $L^1$ convergence under simultaneous convergence of phase-space densities and
free-streaming times $t_n \to t_{\mathrm{lim}}$. -/
theorem tendsto_L1_phaseShear_of_dispersive_tendsto {d : ℕ}
    {g : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {gLim : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℕ → ℝ} {tLim : ℝ}
    (hg_int : ∀ n, Integrable (g n) volume)
    (hgLim_int : Integrable gLim volume)
    (hg_lim : Tendsto (fun n ↦ ∫ p, |g n p - gLim p|) atTop (𝓝 0))
    (ht_lim : Tendsto t atTop (𝓝 tLim)) :
    Tendsto (fun n ↦
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |g n (p.1 - t n • p.2, p.2) - gLim (p.1 - tLim • p.2, p.2)|) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hshift_lim : Tendsto (fun n ↦
      ∫ p : E × E, |gLim (p.1 + (tLim - t n) • p.2, p.2) - gLim p|) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun n ↦ tLim - t n) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := tLim)).sub ht_lim
    exact (tendsto_L1_phaseShear_shift hgLim_int).comp hdiff
  have hsum_lim : Tendsto (fun n ↦
      (∫ p : E × E, |g n p - gLim p|) +
        ∫ p : E × E, |gLim (p.1 + (tLim - t n) • p.2, p.2) - gLim p|) atTop (𝓝 0) := by
    simpa only [add_zero] using hg_lim.add hshift_lim
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hsum_lim
  have h1_int : Integrable (fun p : E × E ↦
      |g n (p.1 - t n • p.2, p.2) - gLim (p.1 - t n • p.2, p.2)|) volume := by
    have h0 := (integrable_phaseShear_iff (-t n) (fun p ↦ |g n p - gLim p|)).mpr
      ((hg_int n).sub hgLim_int).abs
    simpa only [neg_smul, ← sub_eq_add_neg] using h0
  have h2_int : Integrable (fun p : E × E ↦
      |gLim (p.1 - t n • p.2, p.2) - gLim (p.1 - tLim • p.2, p.2)|) volume := by
    have hgn : Integrable (fun p : E × E ↦ gLim (p.1 - t n • p.2, p.2)) volume := by
      simpa only [neg_smul, ← sub_eq_add_neg] using
        (integrable_phaseShear_iff (-t n) gLim).mpr hgLim_int
    have hgL : Integrable (fun p : E × E ↦ gLim (p.1 - tLim • p.2, p.2)) volume := by
      simpa only [neg_smul, ← sub_eq_add_neg] using
        (integrable_phaseShear_iff (-tLim) gLim).mpr hgLim_int
    exact (hgn.sub hgL).abs
  have hLHS_int : Integrable (fun p : E × E ↦
      |g n (p.1 - t n • p.2, p.2) - gLim (p.1 - tLim • p.2, p.2)|) volume := by
    have hgn : Integrable (fun p : E × E ↦ g n (p.1 - t n • p.2, p.2)) volume := by
      simpa only [neg_smul, ← sub_eq_add_neg] using
        (integrable_phaseShear_iff (-t n) (g n)).mpr (hg_int n)
    have hgL : Integrable (fun p : E × E ↦ gLim (p.1 - tLim • p.2, p.2)) volume := by
      simpa only [neg_smul, ← sub_eq_add_neg] using
        (integrable_phaseShear_iff (-tLim) gLim).mpr hgLim_int
    exact (hgn.sub hgL).abs
  have h1_eq : (∫ p : E × E, |g n (p.1 - t n • p.2, p.2) - gLim (p.1 - t n • p.2, p.2)|) =
      ∫ p : E × E, |g n p - gLim p| := by
    have hsh := integral_phaseShear_eq (-t n) (fun p : E × E ↦ |g n p - gLim p|)
    simpa only [neg_smul, ← sub_eq_add_neg] using hsh
  have h2_eq : (∫ p : E × E, |gLim (p.1 - t n • p.2, p.2) - gLim (p.1 - tLim • p.2, p.2)|) =
      ∫ p : E × E, |gLim (p.1 + (tLim - t n) • p.2, p.2) - gLim p| := by
    have hsh := integral_phaseShear_eq tLim
      (fun p : E × E ↦ |gLim (p.1 - t n • p.2, p.2) - gLim (p.1 - tLim • p.2, p.2)|)
    rw [← hsh]
    congr 1; ext p
    have hv1 : p.1 + tLim • p.2 - t n • p.2 = p.1 + (tLim - t n) • p.2 := by
      rw [sub_smul]; abel
    have hv2 : p.1 + tLim • p.2 - tLim • p.2 = p.1 := add_sub_cancel_right p.1 (tLim • p.2)
    rw [hv1, hv2]
  calc (∫ p : E × E, |g n (p.1 - t n • p.2, p.2) - gLim (p.1 - tLim • p.2, p.2)|)
      ≤ ∫ p : E × E, (|g n (p.1 - t n • p.2, p.2) - gLim (p.1 - t n • p.2, p.2)| +
          |gLim (p.1 - t n • p.2, p.2) - gLim (p.1 - tLim • p.2, p.2)|) :=
        integral_mono hLHS_int (h1_int.add h2_int) fun p ↦ abs_sub_le _ _ _
    _ = (∫ p : E × E, |g n (p.1 - t n • p.2, p.2) - gLim (p.1 - t n • p.2, p.2)|) +
          ∫ p : E × E, |gLim (p.1 - t n • p.2, p.2) - gLim (p.1 - tLim • p.2, p.2)| :=
        integral_add h1_int h2_int
    _ = (∫ p : E × E, |g n p - gLim p|) +
          ∫ p : E × E, |gLim (p.1 + (tLim - t n) • p.2, p.2) - gLim p| := by
        rw [h1_eq, h2_eq]

end PhaseShearContinuity

/-! ### Section 3: Entropy Dissipation Nonnegativity and Parametric Measurability -/

section DissipationAndMeasurability

private lemma sub_mul_log_div_nonneg_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (a - b) * Real.log (a / b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  rcases le_total a b with hle | hge
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
      (Real.log_nonpos (div_pos ha_pos hb_pos).le ((div_le_one hb_pos).mpr hle))
  · exact mul_nonneg (sub_nonneg.mpr hge)
      (Real.log_nonneg ((one_le_div hb_pos).mpr hge))

private lemma boltzmannEntropyDissipation_nonneg_of_nonneg {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ v, 0 ≤ g v) :
    0 ≤ boltzmannEntropyDissipation B g := by
  rw [boltzmannEntropyDissipation_def]
  refine mul_nonneg (by norm_num) (integral_nonneg fun p ↦ integral_nonneg fun ω ↦ ?_)
  rw [mul_assoc]
  exact mul_nonneg (hB.nonneg _ _)
    (sub_mul_log_div_nonneg_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _))
      (mul_nonneg (hg_nn _) (hg_nn _)))

/-- Nonnegativity of the phase-space Boltzmann entropy dissipation functional for any Boltzmann
collision kernel $B$ and nonnegative density $g(x, v) \ge 0$. -/
theorem phaseBoltzmannEntropyDissipation_nonneg {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nn : ∀ x v, 0 ≤ g x v) :
    0 ≤ phaseBoltzmannEntropyDissipation B g := by
  rw [phaseBoltzmannEntropyDissipation_def]
  exact integral_nonneg fun x ↦ boltzmannEntropyDissipation_nonneg_of_nonneg hB (hg_nn x)

/-- Joint measurability of the unregularized Boltzmann gain, loss, and full collision operators
for a measurable collision kernel $B$ and jointly measurable spacetime density $f(t, x, v)$. -/
theorem measurable_boltzmannGainOp_param {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : Measurable (Function.uncurry B))
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        f q.1 q.2.1 q.2.2)) :
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      boltzmannGainOp B (f q.1 q.2.1) q.2.2) ∧
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      boltzmannLossOp B (f q.1 q.2.1) q.2.2) ∧
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      boltzmannCollisionOp B (f q.1 q.2.1) q.2.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hmB : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦ B (p.1.1.2.2 - p.1.2) p.2) :=
    hB.comp (by fun_prop : Continuous fun p : ((ℝ × (E × E)) × E) × E ↦
      (p.1.1.2.2 - p.1.2, p.2)).measurable
  have hp1 : Continuous (fun p : ((ℝ × (E × E)) × E) × E ↦
      (p.1.1.1, (p.1.1.2.1, elasticPostVel p.1.1.2.2 p.1.2 p.2))) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hp2 : Continuous (fun p : ((ℝ × (E × E)) × E) × E ↦
      (p.1.1.1, (p.1.1.2.1, elasticPostVelStar p.1.1.2.2 p.1.2 p.2))) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hm1 : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      f p.1.1.1 p.1.1.2.1 (elasticPostVel p.1.1.2.2 p.1.2 p.2)) :=
    hf_meas.comp hp1.measurable
  have hm2 : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      f p.1.1.1 p.1.1.2.1 (elasticPostVelStar p.1.1.2.2 p.1.2 p.2)) :=
    hf_meas.comp hp2.measurable
  have hGain : Measurable (fun q : ℝ × (E × E) ↦ boltzmannGainOp B (f q.1 q.2.1) q.2.2) := by
    have hsm : StronglyMeasurable (Function.uncurry
        (fun (p : (ℝ × (E × E)) × E) (ω : E) ↦
          B (p.1.2.2 - p.2) ω * f p.1.1 p.1.2.1 (elasticPostVel p.1.2.2 p.2 ω) *
            f p.1.1 p.1.2.1 (elasticPostVelStar p.1.2.2 p.2 ω))) :=
      ((hmB.mul hm1).mul hm2).stronglyMeasurable
    have h1 := hsm.integral_prod_right (ν := sphereSurfaceMeasure d)
    exact (StronglyMeasurable.integral_prod_right (ν := volume) h1).measurable
  have hLoss : Measurable (fun q : ℝ × (E × E) ↦ boltzmannLossOp B (f q.1 q.2.1) q.2.2) := by
    have hA : Measurable (boltzmannAngularIntegral B) :=
      hB.stronglyMeasurable.integral_prod_right.measurable
    have hmL : Measurable (Function.uncurry fun (q : ℝ × (E × E)) (vStar : E) ↦
        boltzmannAngularIntegral B (q.2.2 - vStar) * f q.1 q.2.1 vStar) :=
      (hA.comp (by fun_prop : Continuous fun p : (ℝ × (E × E)) × E ↦
          p.1.2.2 - p.2).measurable).mul
        (hf_meas.comp (by fun_prop : Continuous fun p : (ℝ × (E × E)) × E ↦
          (p.1.1, (p.1.2.1, p.2))).measurable)
    exact hf_meas.mul (hmL.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  exact ⟨hGain, hLoss, hGain.sub hLoss⟩

end DissipationAndMeasurability

/-! ### Section 4: Gain and Loss Local Integrability from Entropy Dissipation -/

section GainLossLocalIntegrability

private lemma gain_div_one_add_le_of_zero_iff {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hz : a = 0 ↔ b * c = 0) :
    a / (1 + b) ≤ 2 * c + (Real.log 2)⁻¹ * ((a - b * c) * Real.log (a / (b * c))) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hbc : b * c = 0 := hz.mp rfl
    rw [hbc]; simp; linarith
  · have hbc_ne : b * c ≠ 0 := fun h ↦ ha_pos.ne' (hz.mpr h)
    have hb_pos : 0 < b := lt_of_le_of_ne hb (left_ne_zero_of_mul hbc_ne).symm
    have hc_pos : 0 < c := lt_of_le_of_ne hc (right_ne_zero_of_mul hbc_ne).symm
    have hdiv := div_one_add_mul_le_min_add_dissip ha_pos hb_pos hc_pos
      (by norm_num : (1 : ℝ) < 2) zero_lt_one
    simp only [one_mul, div_one] at hdiv
    exact hdiv.trans (add_le_add (min_le_right _ _) le_rfl)

private lemma measurable_boltzmannGain_div_lintegral {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : Measurable (Function.uncurry B))
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        f q.1 q.2.1 q.2.2)) :
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      ∫⁻ vStar : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ENNReal.ofReal (boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2 (vStar, ω) /
        (1 + f q.1 q.2.1 q.2.2)) ∂sphereSurfaceMeasure d) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hmB : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦ B (p.1.1.2.2 - p.1.2) p.2) :=
    hB.comp (by fun_prop : Continuous fun p : ((ℝ × (E × E)) × E) × E ↦
      (p.1.1.2.2 - p.1.2, p.2)).measurable
  have hp1 : Continuous (fun p : ((ℝ × (E × E)) × E) × E ↦
      (p.1.1.1, (p.1.1.2.1, elasticPostVel p.1.1.2.2 p.1.2 p.2))) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hp2 : Continuous (fun p : ((ℝ × (E × E)) × E) × E ↦
      (p.1.1.1, (p.1.1.2.1, elasticPostVelStar p.1.1.2.2 p.1.2 p.2))) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hm1 : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      f p.1.1.1 p.1.1.2.1 (elasticPostVel p.1.1.2.2 p.1.2 p.2)) :=
    hf_meas.comp hp1.measurable
  have hm2 : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      f p.1.1.1 p.1.1.2.1 (elasticPostVelStar p.1.1.2.2 p.1.2 p.2)) :=
    hf_meas.comp hp2.measurable
  have hmv : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦ f p.1.1.1 p.1.1.2.1 p.1.1.2.2) :=
    hf_meas.comp (measurable_fst.comp measurable_fst)
  have hH : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      ENNReal.ofReal (boltzmannGainInnerIntegrand B (f p.1.1.1 p.1.1.2.1) p.1.1.2.2 (p.1.2, p.2) /
        (1 + f p.1.1.1 p.1.1.2.1 p.1.1.2.2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (((hmB.mul hm1).mul hm2).div (measurable_const.add hmv))
  exact Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hH)

private lemma boltzmann_gain_term1_le {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {R C_A : ℝ}
    (hC_A : ∀ vStar : EuclideanSpace ℝ (Fin d),
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        boltzmannAngularIntegral B (v - vStar)) ≤ C_A * (1 + ‖vStar‖ ^ 2))
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ x v, 0 ≤ g x v)
    (hg_mom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.2‖ ^ 2) * g p.1 p.2) volume) :
    (∫⁻ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∫⁻ vStar : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ENNReal.ofReal (2 * (B (v - vStar) ω * g x vStar)) ∂sphereSurfaceMeasure d) ≤
      ENNReal.ofReal (2 * (C_A * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.2‖ ^ 2) * g p.1 p.2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_R : Set E := Metric.closedBall 0 R
  have hC_A_nn : 0 ≤ C_A := by
    have h0 := hC_A 0
    have h1 : 0 ≤ ∫ v in B_R, boltzmannAngularIntegral B (v - 0) :=
      setIntegral_nonneg measurableSet_closedBall fun v _ ↦ hB.angularIntegral_nonneg _
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_one] at h0
    linarith
  have hA_int_ball : ∀ vStar : E,
      IntegrableOn (fun v ↦ boltzmannAngularIntegral B (v - vStar)) B_R volume := fun vStar ↦ by
    have hmp := measurePreserving_sub_right (volume : Measure E) vStar
    have hpre : (fun v ↦ v - vStar) ⁻¹' Metric.closedBall (-vStar) R = B_R := by
      ext v; simp [B_R, Metric.mem_closedBall, dist_eq_norm]
    have hres := hmp.restrict_preimage_emb (measurableEmbedding_subRight vStar)
      (Metric.closedBall (-vStar) R)
    rw [hpre] at hres
    exact (hres.integrable_comp_emb (measurableEmbedding_subRight vStar)).mpr
      (hB.locallyIntegrable_angularIntegral.integrableOn_isCompact (isCompact_closedBall _ _))
  have hT1_meas : Measurable (fun q : ((E × E) × E) × E ↦
      ENNReal.ofReal (2 * (B (q.1.1.2 - q.1.2) q.2 * g q.1.1.1 q.1.2))) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
      ((hB.measurable.comp (by fun_prop : Continuous fun q : ((E × E) × E) × E ↦
          (q.1.1.2 - q.1.2, q.2)).measurable).mul
        (hg_meas.comp (by fun_prop : Continuous fun q : ((E × E) × E) × E ↦
          (q.1.1.1, q.1.2)).measurable)))
  have hT1_split : ∀ x v vStar : E,
      (∫⁻ ω, ENNReal.ofReal (2 * (B (v - vStar) ω * g x vStar)) ∂sphereSurfaceMeasure d) =
        ENNReal.ofReal 2 * (ENNReal.ofReal (g x vStar) *
          ∫⁻ ω, ENNReal.ofReal (B (v - vStar) ω) ∂sphereSurfaceMeasure d) := by
    intro x v vStar
    have hm : Measurable (fun ω : E ↦ ENNReal.ofReal (B (v - vStar) ω)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (hB.measurable.comp (measurable_const.prodMk measurable_id))
    have hrew : (fun ω : E ↦ ENNReal.ofReal (2 * (B (v - vStar) ω * g x vStar))) =
        fun ω ↦ ENNReal.ofReal 2 * (ENNReal.ofReal (g x vStar) *
          ENNReal.ofReal (B (v - vStar) ω)) := by
      ext ω
      rw [ENNReal.ofReal_mul (by norm_num), mul_comm (B (v - vStar) ω),
        ENNReal.ofReal_mul (hg_nn x vStar)]
    rw [hrew, lintegral_const_mul _ (hm.const_mul _), lintegral_const_mul _ hm]
  calc (∫⁻ x : E, ∫⁻ v in B_R, ∫⁻ vStar : E,
          ∫⁻ ω, ENNReal.ofReal (2 * (B (v - vStar) ω * g x vStar)) ∂sphereSurfaceMeasure d)
      = ∫⁻ x : E, ∫⁻ vStar : E, ∫⁻ v in B_R,
          ∫⁻ ω, ENNReal.ofReal (2 * (B (v - vStar) ω * g x vStar))
            ∂sphereSurfaceMeasure d := by
        refine lintegral_congr fun x ↦ ?_
        have hm : Measurable (Function.uncurry fun v vStar : E ↦
            ∫⁻ ω, ENNReal.ofReal (2 * (B (v - vStar) ω * g x vStar))
              ∂sphereSurfaceMeasure d) :=
          (Measurable.lintegral_prod_right' hT1_meas).comp
            ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        exact lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ x : E, ∫⁻ vStar : E,
          ENNReal.ofReal 2 * (ENNReal.ofReal (g x vStar) *
            ∫⁻ v in B_R,
              ∫⁻ ω, ENNReal.ofReal (B (v - vStar) ω) ∂sphereSurfaceMeasure d) := by
        refine lintegral_congr fun x ↦ lintegral_congr fun vStar ↦ ?_
        simp_rw [hT1_split x _ vStar]
        have hm : Measurable (fun v : E ↦
            ∫⁻ ω, ENNReal.ofReal (B (v - vStar) ω) ∂sphereSurfaceMeasure d) :=
          (Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp
            hB.measurable)).comp (measurable_id.sub measurable_const)
        rw [lintegral_const_mul _ (hm.const_mul _), lintegral_const_mul _ hm]
    _ ≤ ∫⁻ x : E, ∫⁻ vStar : E,
          ENNReal.ofReal 2 * (ENNReal.ofReal (g x vStar) *
            ENNReal.ofReal (C_A * (1 + ‖vStar‖ ^ 2))) := by
        refine lintegral_mono fun x ↦ lintegral_mono fun vStar ↦ ?_
        gcongr
        have hae_v : ∀ᵐ v : E ∂volume.restrict B_R,
            (∫⁻ ω, ENNReal.ofReal (B (v - vStar) ω) ∂sphereSurfaceMeasure d) =
              ENNReal.ofReal (boltzmannAngularIntegral B (v - vStar)) := by
          have hshift : ∀ᵐ v : E ∂volume,
              Integrable (B (v - vStar)) (sphereSurfaceMeasure d) :=
            (measurePreserving_sub_right (volume : Measure E) vStar).quasiMeasurePreserving.ae
              hB.ae_integrable
          refine (ae_restrict_of_ae hshift).mono fun v hv ↦ ?_
          rw [boltzmannAngularIntegral_apply,
            ofReal_integral_eq_lintegral_ofReal hv (Eventually.of_forall fun ω ↦ hB.nonneg _ _)]
        rw [lintegral_congr_ae hae_v,
          ← ofReal_integral_eq_lintegral_ofReal (hA_int_ball vStar)
            (Eventually.of_forall fun v ↦ hB.angularIntegral_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hC_A vStar)
    _ = ENNReal.ofReal (2 * (C_A * ∫ p : E × E, (1 + ‖p.2‖ ^ 2) * g p.1 p.2)) := by
        have hrew : ∀ x vStar : E,
            ENNReal.ofReal 2 * (ENNReal.ofReal (g x vStar) *
              ENNReal.ofReal (C_A * (1 + ‖vStar‖ ^ 2))) =
            ENNReal.ofReal ((2 * C_A) * ((1 + ‖vStar‖ ^ 2) * g x vStar)) := fun x vStar ↦ by
          rw [← ENNReal.ofReal_mul (hg_nn x vStar), ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
        simp_rw [hrew]
        have hm : Measurable (fun p : E × E ↦
            ENNReal.ofReal ((2 * C_A) * ((1 + ‖p.2‖ ^ 2) * g p.1 p.2))) :=
          ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
            ((measurable_const.add
              (continuous_norm.measurable.comp measurable_snd |>.pow_const 2)).mul hg_meas))
        rw [← lintegral_prod _ hm.aemeasurable, ← Measure.volume_eq_prod,
          ← ofReal_integral_eq_lintegral_ofReal (hg_mom.const_mul (2 * C_A))
            (Eventually.of_forall fun p ↦ mul_nonneg (by positivity)
              (mul_nonneg (by positivity) (hg_nn p.1 p.2))),
          integral_const_mul, mul_assoc]

private lemma boltzmann_gain_term2_pt_le {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (R : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (hDiss_int : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      B (q.1.1 - q.1.2) q.2 *
        (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2) -
          g q.1.1 * g q.1.2) *
        Real.log ((g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2)) /
          (g q.1.1 * g q.1.2))) ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∫⁻ vStar : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ENNReal.ofReal ((Real.log 2)⁻¹ * (B (v - vStar) ω *
        (g (elasticPostVel v vStar ω) * g (elasticPostVelStar v vStar ω) - g v * g vStar) *
        Real.log ((g (elasticPostVel v vStar ω) * g (elasticPostVelStar v vStar ω)) /
          (g v * g vStar)))) ∂sphereSurfaceMeasure d) ≤
      ENNReal.ofReal (4 * (Real.log 2)⁻¹ * boltzmannEntropyDissipation B g) := by
  let E := EuclideanSpace ℝ (Fin d)
  let D : (E × E) × E → ℝ := fun q ↦
    B (q.1.1 - q.1.2) q.2 *
      (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2) -
        g q.1.1 * g q.1.2) *
      Real.log ((g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2)) /
        (g q.1.1 * g q.1.2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD_nn : ∀ q, 0 ≤ D q := fun q ↦ by
    dsimp only [D]; rw [mul_assoc]
    exact mul_nonneg (hB.nonneg _ _)
      (sub_mul_log_div_nonneg_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _))
        (mul_nonneg (hg_nn _) (hg_nn _)))
  have hD_meas : Measurable (fun q : (E × E) × E ↦ ENNReal.ofReal (D q)) := by
    have hp1 : Continuous (fun q : (E × E) × E ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
      simp only [elasticPostVel_apply]; fun_prop
    have hp2 : Continuous (fun q : (E × E) × E ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
      simp only [elasticPostVelStar_apply]; fun_prop
    have hmB : Measurable (fun q : (E × E) × E ↦ B (q.1.1 - q.1.2) q.2) :=
      hB.measurable.comp (by fun_prop : Continuous fun q : (E × E) × E ↦
        (q.1.1 - q.1.2, q.2)).measurable
    have hg1 : Measurable (fun q : (E × E) × E ↦ g (elasticPostVel q.1.1 q.1.2 q.2)) :=
      hg_meas.comp hp1.measurable
    have hg2 : Measurable (fun q : (E × E) × E ↦ g (elasticPostVelStar q.1.1 q.1.2 q.2)) :=
      hg_meas.comp hp2.measurable
    have hgv : Measurable (fun q : (E × E) × E ↦ g q.1.1) :=
      hg_meas.comp (measurable_fst.comp measurable_fst)
    have hgvs : Measurable (fun q : (E × E) × E ↦ g q.1.2) :=
      hg_meas.comp (measurable_snd.comp measurable_fst)
    exact ENNReal.continuous_ofReal.measurable.comp
      ((hmB.mul ((hg1.mul hg2).sub (hgv.mul hgvs))).mul
        (Real.measurable_log.comp ((hg1.mul hg2).div (hgv.mul hgvs))))
  have hm_pair : Measurable (fun p : E × E ↦
      ∫⁻ ω, ENNReal.ofReal (D (p, ω)) ∂sphereSurfaceMeasure d) :=
    Measurable.lintegral_prod_right' hD_meas
  have hpull_ω : ∀ v vStar : E,
      (∫⁻ ω, ENNReal.ofReal ((Real.log 2)⁻¹ * D ((v, vStar), ω))
          ∂sphereSurfaceMeasure d) =
        ENNReal.ofReal (Real.log 2)⁻¹ *
          ∫⁻ ω, ENNReal.ofReal (D ((v, vStar), ω)) ∂sphereSurfaceMeasure d := by
    intro v vStar
    simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hlog2.le)]
    exact lintegral_const_mul _ (hD_meas.comp (measurable_const.prodMk measurable_id))
  have hpull_vs : ∀ v : E,
      (∫⁻ vStar : E, ENNReal.ofReal (Real.log 2)⁻¹ *
        ∫⁻ ω, ENNReal.ofReal (D ((v, vStar), ω)) ∂sphereSurfaceMeasure d) =
        ENNReal.ofReal (Real.log 2)⁻¹ *
          ∫⁻ vStar : E,
            ∫⁻ ω, ENNReal.ofReal (D ((v, vStar), ω)) ∂sphereSurfaceMeasure d :=
    fun v ↦ lintegral_const_mul _ (hm_pair.comp (measurable_const.prodMk measurable_id))
  change (∫⁻ v in Metric.closedBall (0 : E) R, ∫⁻ vStar : E,
      ∫⁻ ω, ENNReal.ofReal ((Real.log 2)⁻¹ * D ((v, vStar), ω)) ∂sphereSurfaceMeasure d) ≤ _
  simp_rw [hpull_ω, hpull_vs]
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hm_pair)]
  have hball_le :
      (∫⁻ v in Metric.closedBall (0 : E) R, ∫⁻ vStar : E,
        ∫⁻ ω, ENNReal.ofReal (D ((v, vStar), ω)) ∂sphereSurfaceMeasure d) ≤
        ∫⁻ q, ENNReal.ofReal (D q) ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    rw [← lintegral_prod _ hm_pair.aemeasurable, ← lintegral_prod _ hD_meas.aemeasurable]
  calc ENNReal.ofReal (Real.log 2)⁻¹ *
          (∫⁻ v in Metric.closedBall (0 : E) R, ∫⁻ vStar : E,
            ∫⁻ ω, ENNReal.ofReal (D ((v, vStar), ω)) ∂sphereSurfaceMeasure d)
      ≤ ENNReal.ofReal (Real.log 2)⁻¹ *
          ∫⁻ q, ENNReal.ofReal (D q)
            ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
        gcongr
    _ = ENNReal.ofReal (4 * (Real.log 2)⁻¹ * boltzmannEntropyDissipation B g) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hDiss_int (Eventually.of_forall hD_nn),
          integral_prod _ hDiss_int,
          show (∫ p : E × E,
              ∫ ω, D (p, ω) ∂sphereSurfaceMeasure d ∂(volume.prod volume)) =
              4 * boltzmannEntropyDissipation B g by
            rw [boltzmannEntropyDissipation_def, Measure.volume_eq_prod]; ring,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hlog2.le)]
        congr 1; ring

private lemma boltzmann_gain_cylinder_lintegral_lt_top {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {C₀ T R : ℝ} (hR : 0 < R)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        f q.1 q.2.1 q.2.2))
    (hf_nn : ∀ t x v, 0 ≤ f t x v)
    (hmom : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.2‖ ^ 2) * f t p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.2‖ ^ 2) * f t p.1 p.2) ≤ C₀)
    (hdiss_intOn : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      boltzmannEntropyDissipation B (f q.1 q.2)) (Set.Ioc 0 T ×ˢ Set.univ) volume)
    (hdiss_inner : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ᵐ x ∂volume,
      Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        B (q.1.1 - q.1.2) q.2 *
          (f s x (elasticPostVel q.1.1 q.1.2 q.2) * f s x (elasticPostVelStar q.1.1 q.1.2 q.2) -
            f s x q.1.1 * f s x q.1.2) *
          Real.log ((f s x (elasticPostVel q.1.1 q.1.2 q.2) *
              f s x (elasticPostVelStar q.1.1 q.1.2 q.2)) /
            (f s x q.1.1 * f s x q.1.2)))
        ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hzero : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ᵐ x ∂volume,
      ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
        0 < B (q.1.1 - q.1.2) q.2 →
          (f s x (elasticPostVel q.1.1 q.1.2 q.2) *
              f s x (elasticPostVelStar q.1.1 q.1.2 q.2) = 0 ↔
            f s x q.1.1 * f s x q.1.2 = 0)) :
    (∫⁻ q in Set.Ioc (0 : ℝ) T ×ˢ
        (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R),
      ∫⁻ vStar : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ENNReal.ofReal (boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2 (vStar, ω) /
        (1 + f q.1 q.2.1 q.2.2)) ∂sphereSurfaceMeasure d) < ⊤ := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_R : Set E := Metric.closedBall 0 R
  obtain ⟨C_A, hC_A_nn, hC_A⟩ := boltzmann_angular_global_ball_bound hB hR
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let G : ℝ × (E × E) → ℝ≥0∞ := fun q ↦
    ∫⁻ vStar : E, ∫⁻ ω,
      ENNReal.ofReal (boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2 (vStar, ω) /
        (1 + f q.1 q.2.1 q.2.2)) ∂sphereSurfaceMeasure d
  have hG_meas : Measurable G := measurable_boltzmannGain_div_lintegral hB.measurable hf_meas
  have hrew_prod : (∫⁻ q in Set.Ioc (0 : ℝ) T ×ˢ (Set.univ ×ˢ B_R), G q) =
      ∫⁻ s in Set.Ioc (0 : ℝ) T, ∫⁻ x : E, ∫⁻ v in B_R, G (s, (x, v)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hG_meas.aemeasurable]
    refine lintegral_congr fun s ↦ ?_
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    exact lintegral_prod _ (hG_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hae_s : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) T),
      (∫⁻ x : E, ∫⁻ v in B_R, G (s, (x, v))) ≤
        ENNReal.ofReal (2 * (C_A * max C₀ 0)) +
          ∫⁻ x : E,
            ENNReal.ofReal (4 * (Real.log 2)⁻¹ * boltzmannEntropyDissipation B (f s x)) := by
    have hsub_T : Set.Ioc (0 : ℝ) T ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
    have hm_Ioc := ae_restrict_of_ae_restrict_of_subset hsub_T hmom
    have hd_Ioc := ae_restrict_of_ae_restrict_of_subset hsub_T hdiss_inner
    have hz_Ioc := ae_restrict_of_ae_restrict_of_subset hsub_T hzero
    filter_upwards [hm_Ioc, hd_Ioc, hz_Ioc] with s hs_mom hs_diss hs_zero
    have hf_s : Measurable (Function.uncurry (f s)) :=
      hf_meas.comp (measurable_const.prodMk measurable_id)
    let T1 : E → ℝ≥0∞ := fun x ↦ ∫⁻ v in B_R, ∫⁻ vStar : E,
      ∫⁻ ω, ENNReal.ofReal (2 * (B (v - vStar) ω * f s x vStar)) ∂sphereSurfaceMeasure d
    let T2 : E → ℝ≥0∞ := fun x ↦ ∫⁻ v in B_R, ∫⁻ vStar : E,
      ∫⁻ ω, ENNReal.ofReal ((Real.log 2)⁻¹ * (B (v - vStar) ω *
        (f s x (elasticPostVel v vStar ω) * f s x (elasticPostVelStar v vStar ω) -
          f s x v * f s x vStar) *
        Real.log ((f s x (elasticPostVel v vStar ω) * f s x (elasticPostVelStar v vStar ω)) /
          (f s x v * f s x vStar)))) ∂sphereSurfaceMeasure d
    have hT1_meas : Measurable T1 := by
      have hm : Measurable (fun q : ((E × E) × E) × E ↦
          ENNReal.ofReal (2 * (B (q.1.1.2 - q.1.2) q.2 * f s q.1.1.1 q.1.2))) :=
        ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
          ((hB.measurable.comp (by fun_prop : Continuous fun q : ((E × E) × E) × E ↦
              (q.1.1.2 - q.1.2, q.2)).measurable).mul
            (hf_s.comp (by fun_prop : Continuous fun q : ((E × E) × E) × E ↦
              (q.1.1.1, q.1.2)).measurable)))
      exact Measurable.lintegral_prod_right'
        (Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hm))
    have hpt_x : ∀ᵐ x : E ∂volume, (∫⁻ v in B_R, G (s, (x, v))) ≤ T1 x + T2 x := by
      filter_upwards [hs_zero] with x hx_zero
      have hvv_ae : ∀ᵐ v : E ∂volume.restrict B_R, ∀ᵐ vStar : E ∂volume,
          ∀ᵐ ω ∂sphereSurfaceMeasure d,
            0 < B (v - vStar) ω →
              (f s x (elasticPostVel v vStar ω) * f s x (elasticPostVelStar v vStar ω) = 0 ↔
                f s x v * f s x vStar = 0) :=
        ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hx_zero))
      have hT1_v_meas : Measurable (fun v : E ↦ ∫⁻ vStar : E,
          ∫⁻ ω, ENNReal.ofReal (2 * (B (v - vStar) ω * f s x vStar))
            ∂sphereSurfaceMeasure d) := by
        have hm : Measurable (fun q : (E × E) × E ↦
            ENNReal.ofReal (2 * (B (q.1.1 - q.1.2) q.2 * f s x q.1.2))) :=
          ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
            ((hB.measurable.comp (by fun_prop : Continuous fun q : (E × E) × E ↦
                (q.1.1 - q.1.2, q.2)).measurable).mul
              (hf_s.comp (measurable_const.prodMk (measurable_snd.comp measurable_fst)))))
        exact Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hm)
      rw [← lintegral_add_left hT1_v_meas]
      refine lintegral_mono_ae (hvv_ae.mono fun v hv ↦ ?_)
      have hT1_vs_meas : Measurable (fun vStar : E ↦
          ∫⁻ ω, ENNReal.ofReal (2 * (B (v - vStar) ω * f s x vStar))
            ∂sphereSurfaceMeasure d) := by
        have hm : Measurable (fun q : E × E ↦
            ENNReal.ofReal (2 * (B (v - q.1) q.2 * f s x q.1))) :=
          ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
            ((hB.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).mul
              (hf_s.comp (measurable_const.prodMk measurable_fst))))
        exact Measurable.lintegral_prod_right' hm
      rw [← lintegral_add_left hT1_vs_meas]
      refine lintegral_mono_ae (hv.mono fun vStar hvStar ↦ ?_)
      have hT1_ω_meas : Measurable (fun ω : E ↦
          ENNReal.ofReal (2 * (B (v - vStar) ω * f s x vStar))) :=
        ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
          ((hB.measurable.comp (measurable_const.prodMk measurable_id)).mul measurable_const))
      rw [← lintegral_add_left hT1_ω_meas]
      refine lintegral_mono_ae (hvStar.mono fun ω hω ↦ ?_)
      have hκ_nn : 0 ≤ B (v - vStar) ω := hB.nonneg _ _
      have hdom : boltzmannGainInnerIntegrand B (f s x) v (vStar, ω) / (1 + f s x v) ≤
          2 * (B (v - vStar) ω * f s x vStar) +
            (Real.log 2)⁻¹ * (B (v - vStar) ω *
              (f s x (elasticPostVel v vStar ω) * f s x (elasticPostVelStar v vStar ω) -
                f s x v * f s x vStar) *
              Real.log ((f s x (elasticPostVel v vStar ω) *
                  f s x (elasticPostVelStar v vStar ω)) /
                (f s x v * f s x vStar))) := by
        rw [boltzmannGainInnerIntegrand_apply]
        rcases eq_or_lt_of_le hκ_nn with hκ0 | hκ_pos
        · rw [← hκ0]; simp
        · have hineq := gain_div_one_add_le_of_zero_iff
            (mul_nonneg (hf_nn s x _) (hf_nn s x _)) (hf_nn s x v) (hf_nn s x vStar) (hω hκ_pos)
          have hmul := mul_le_mul_of_nonneg_left hineq hκ_nn
          have hL : B (v - vStar) ω * f s x (elasticPostVel v vStar ω) *
              f s x (elasticPostVelStar v vStar ω) / (1 + f s x v) =
              B (v - vStar) ω * (f s x (elasticPostVel v vStar ω) *
                f s x (elasticPostVelStar v vStar ω) / (1 + f s x v)) := by ring
          rw [hL]
          linarith
      exact (ENNReal.ofReal_le_ofReal hdom).trans_eq (ENNReal.ofReal_add
        (mul_nonneg (by norm_num) (mul_nonneg hκ_nn (hf_nn s x vStar)))
        (mul_nonneg (inv_nonneg.mpr hlog2.le) (by
          rw [mul_assoc]
          exact mul_nonneg hκ_nn
            (sub_mul_log_div_nonneg_of_nonneg (mul_nonneg (hf_nn s x _) (hf_nn s x _))
              (mul_nonneg (hf_nn s x _) (hf_nn s x _))))))
    have hT1_bound : (∫⁻ x : E, T1 x) ≤ ENNReal.ofReal (2 * (C_A * max C₀ 0)) := by
      refine (boltzmann_gain_term1_le hB hC_A hf_s (hf_nn s) hs_mom.1).trans ?_
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hs_mom.2.trans (le_max_left _ _)) hC_A_nn) (by norm_num))
    have hT2_bound : (∫⁻ x : E, T2 x) ≤
        ∫⁻ x : E,
          ENNReal.ofReal (4 * (Real.log 2)⁻¹ * boltzmannEntropyDissipation B (f s x)) := by
      refine lintegral_mono_ae (hs_diss.mono fun x hx ↦ ?_)
      exact boltzmann_gain_term2_pt_le hB R
        (hf_s.comp (measurable_const.prodMk measurable_id)) (hf_nn s x) hx
    calc (∫⁻ x : E, ∫⁻ v in B_R, G (s, (x, v)))
        ≤ ∫⁻ x : E, (T1 x + T2 x) := lintegral_mono_ae hpt_x
      _ = (∫⁻ x : E, T1 x) + ∫⁻ x : E, T2 x := lintegral_add_left hT1_meas T2
      _ ≤ ENNReal.ofReal (2 * (C_A * max C₀ 0)) +
            ∫⁻ x : E,
              ENNReal.ofReal (4 * (Real.log 2)⁻¹ * boltzmannEntropyDissipation B (f s x)) :=
          add_le_add hT1_bound hT2_bound
  have hD_fin : (∫⁻ s in Set.Ioc (0 : ℝ) T, ∫⁻ x : E,
      ENNReal.ofReal (4 * (Real.log 2)⁻¹ * boltzmannEntropyDissipation B (f s x))) < ⊤ := by
    have hD_int : IntegrableOn (fun q : ℝ × E ↦
        4 * (Real.log 2)⁻¹ * boltzmannEntropyDissipation B (f q.1 q.2))
        (Set.Ioc 0 T ×ˢ Set.univ) volume :=
      hdiss_intOn.const_mul (4 * (Real.log 2)⁻¹)
    have hD_aem : AEMeasurable (fun q : ℝ × E ↦
        ENNReal.ofReal (4 * (Real.log 2)⁻¹ * boltzmannEntropyDissipation B (f q.1 q.2)))
        ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume) := by
      have h0 := hD_int.aestronglyMeasurable.aemeasurable
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h0
      exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable h0
    have heq : (∫⁻ s in Set.Ioc (0 : ℝ) T, ∫⁻ x : E,
          ENNReal.ofReal (4 * (Real.log 2)⁻¹ * boltzmannEntropyDissipation B (f s x))) =
        ENNReal.ofReal (∫ q in Set.Ioc 0 T ×ˢ Set.univ,
          4 * (Real.log 2)⁻¹ * boltzmannEntropyDissipation B (f q.1 q.2)) := by
      rw [← lintegral_prod _ hD_aem, ← Measure.restrict_univ (μ := (volume : Measure E)),
        Measure.prod_restrict, ← Measure.volume_eq_prod,
        ← ofReal_integral_eq_lintegral_ofReal hD_int (Eventually.of_forall fun q ↦
          mul_nonneg (by positivity) (boltzmannEntropyDissipation_nonneg_of_nonneg hB (hf_nn _ _)))]
    rw [heq]
    exact ENNReal.ofReal_lt_top
  rw [hrew_prod]
  refine lt_of_le_of_lt (lintegral_mono_ae hae_s) ?_
  rw [lintegral_add_left measurable_const, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, hD_fin⟩

private lemma boltzmann_loss_cylinder_bounds {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {C₀ T R : ℝ} (hR : 0 < R)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        f q.1 q.2.1 q.2.2))
    (hf_nn : ∀ t x v, 0 ≤ f t x v)
    (hmom : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.2‖ ^ 2) * f t p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.2‖ ^ 2) * f t p.1 p.2) ≤ C₀) :
    (∀ᵐ q ∂volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ
        (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)),
      Integrable (boltzmannLossInnerIntegrand B (f q.1 q.2.1) q.2.2) volume) ∧
    IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        boltzmannLossOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2))
      (Set.Ioc (0 : ℝ) T ×ˢ
        (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R))
      volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_R : Set E := Metric.closedBall 0 R
  let Cyl : Set (ℝ × (E × E)) := Set.Ioc (0 : ℝ) T ×ˢ (Set.univ ×ˢ B_R)
  obtain ⟨C_A, hC_A_nn, hC_A⟩ := boltzmann_angular_global_ball_bound hB hR
  have hA_meas : Measurable (boltzmannAngularIntegral B) :=
    hB.measurable.stronglyMeasurable.integral_prod_right.measurable
  have hInner_meas : Measurable (fun p : (ℝ × (E × E)) × E ↦
      boltzmannAngularIntegral B (p.1.2.2 - p.2) * f p.1.1 p.1.2.1 p.2) :=
    (hA_meas.comp (by fun_prop : Continuous fun p : (ℝ × (E × E)) × E ↦
        p.1.2.2 - p.2).measurable).mul
      (hf_meas.comp (by fun_prop : Continuous fun p : (ℝ × (E × E)) × E ↦
        (p.1.1, (p.1.2.1, p.2))).measurable)
  let L_lint : ℝ × (E × E) → ℝ≥0∞ := fun q ↦
    ∫⁻ vStar : E,
      ENNReal.ofReal (boltzmannAngularIntegral B (q.2.2 - vStar) * f q.1 q.2.1 vStar)
  have hL_lint_meas : Measurable L_lint :=
    Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp hInner_meas)
  have hL_fin : (∫⁻ q in Cyl, L_lint q) < ⊤ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hL_lint_meas.aemeasurable]
    have hae_s : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) T),
        (∫⁻ p in Set.univ ×ˢ B_R, L_lint (s, p)) ≤ ENNReal.ofReal (C_A * max C₀ 0) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self hmom] with s hs
      have hf_s : Measurable (Function.uncurry (f s)) :=
        hf_meas.comp (measurable_const.prodMk measurable_id)
      obtain ⟨hFreq_int, hFreq_le, hae_inner⟩ :=
        integrableOn_boltzmannLossFreq_ball hB hC_A hf_s (hf_nn s) hs.1
      have heq_p : ∀ᵐ p : E × E ∂volume.restrict (Set.univ ×ˢ B_R),
          L_lint (s, p) = ENNReal.ofReal (boltzmannLossFreq B (f s p.1) p.2) :=
        hae_inner.mono fun p hp ↦ by
          rw [boltzmannLossFreq_apply,
            ofReal_integral_eq_lintegral_ofReal hp (Eventually.of_forall fun vStar ↦
              mul_nonneg (hB.angularIntegral_nonneg _) (hf_nn s p.1 vStar))]
      rw [lintegral_congr_ae heq_p,
        ← ofReal_integral_eq_lintegral_ofReal hFreq_int (Eventually.of_forall fun p ↦
          boltzmannLossFreq_nonneg hB (hf_nn s p.1) p.2)]
      exact ENNReal.ofReal_le_ofReal (hFreq_le.trans (mul_le_mul_of_nonneg_left
        (hs.2.trans (le_max_left _ _)) hC_A_nn))
    refine lt_of_le_of_lt (lintegral_mono_ae hae_s) ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hae_loss : ∀ᵐ q ∂volume.restrict Cyl,
      Integrable (boltzmannLossInnerIntegrand B (f q.1 q.2.1) q.2.2) volume := by
    refine (ae_lt_top hL_lint_meas hL_fin.ne).mono fun q hq ↦ ?_
    refine ⟨(hInner_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq :
        (∫⁻ vStar : E, ‖boltzmannLossInnerIntegrand B (f q.1 q.2.1) q.2.2 vStar‖ₑ) =
        L_lint q :=
      lintegral_congr fun vStar ↦ by
        rw [boltzmannLossInnerIntegrand_apply,
          Real.eNorm_eq_ofReal (mul_nonneg (hB.angularIntegral_nonneg _) (hf_nn q.1 q.2.1 vStar))]
    rw [heq]
    exact hq
  have hint_loss : IntegrableOn (fun q : ℝ × (E × E) ↦
      boltzmannLossOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2)) Cyl volume := by
    have hm : Measurable (fun q : ℝ × (E × E) ↦
        boltzmannLossOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2)) :=
      (measurable_boltzmannGainOp_param hB.measurable hf_meas).2.1.div
        (measurable_const.add hf_meas)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun q ↦ ?_) hL_fin
    have hnn : 0 ≤ boltzmannLossOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2) :=
      div_nonneg (mul_nonneg (hf_nn _ _ _) (boltzmannLossFreq_nonneg hB (hf_nn _ _) _))
        (by linarith [hf_nn q.1 q.2.1 q.2.2])
    have hle_freq : boltzmannLossOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2) ≤
        boltzmannLossFreq B (f q.1 q.2.1) q.2.2 := by
      rw [boltzmannLossOp_eq_mul_lossFreq, div_le_iff₀ (by linarith [hf_nn q.1 q.2.1 q.2.2])]
      nlinarith [boltzmannLossFreq_nonneg hB (hf_nn q.1 q.2.1) q.2.2, hf_nn q.1 q.2.1 q.2.2]
    rw [Real.eNorm_eq_ofReal hnn]
    exact (ENNReal.ofReal_le_ofReal hle_freq).trans (ofReal_integral_le_lintegral_ofReal
      (Eventually.of_forall fun vStar ↦
        mul_nonneg (hB.angularIntegral_nonneg _) (hf_nn q.1 q.2.1 vStar)))
  exact ⟨hae_loss, hint_loss⟩

private lemma ae_Ioi_univ_of_cylinders {d : ℕ}
    {P : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → Prop}
    (h : ∀ T R : ℕ, ∀ᵐ q ∂volume.restrict
      (Set.Ioc (0 : ℝ) ((T : ℝ) + 1) ×ˢ
        (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1))), P q) :
    ∀ᵐ q ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), P q := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ), ae_iff]
  have hsub : {q : ℝ × (E × E) | ¬ (q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ → P q)} ⊆
      ⋃ (T : ℕ) (R : ℕ), {q : ℝ × (E × E) |
        q ∈ Set.Ioc (0 : ℝ) ((T : ℝ) + 1) ×ˢ
          (Set.univ ×ˢ Metric.closedBall (0 : E) ((R : ℝ) + 1)) ∧ ¬ P q} := fun q hq ↦ by
    push Not at hq
    obtain ⟨T, hT⟩ := exists_nat_ge q.1
    obtain ⟨R, hR⟩ := exists_nat_ge ‖q.2.2‖
    have hR1 : q.2.2 ∈ Metric.closedBall (0 : E) ((R : ℝ) + 1) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (by linarith : ‖q.2.2‖ ≤ (R : ℝ) + 1)
    exact mem_iUnion.mpr ⟨T, mem_iUnion.mpr
      ⟨R, ⟨⟨hq.1.1, by linarith⟩, ⟨trivial, hR1⟩⟩, hq.2⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun T ↦ measure_iUnion_null fun R ↦ ?_)
  have hTR := h T R
  rw [ae_restrict_iff' (measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_closedBall)),
    ae_iff] at hTR
  refine measure_mono_null ?_ hTR
  intro q hq hmem
  exact hq.2 (hmem hq.1)

private lemma locallyIntegrableOn_Ioi_univ_of_cylinders {d : ℕ}
    {F : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    (h : ∀ T R : ℕ, IntegrableOn F
      (Set.Ioc (0 : ℝ) ((T : ℝ) + 1) ×ˢ
        (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1)))
      volume) :
    LocallyIntegrableOn F (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  intro q hq
  obtain ⟨T, hT⟩ := exists_nat_gt q.1
  obtain ⟨R, hR⟩ := exists_nat_gt ‖q.2.2‖
  let U : Set (ℝ × (E × E)) :=
    Set.Ioo (0 : ℝ) ((T : ℝ) + 1) ×ˢ (Set.univ ×ˢ Metric.ball (0 : E) ((R : ℝ) + 1))
  let Cyl : Set (ℝ × (E × E)) :=
    Set.Ioc (0 : ℝ) ((T : ℝ) + 1) ×ˢ (Set.univ ×ˢ Metric.closedBall (0 : E) ((R : ℝ) + 1))
  have hU_open : IsOpen U := isOpen_Ioo.prod (isOpen_univ.prod Metric.isOpen_ball)
  have hR1 : q.2.2 ∈ Metric.ball (0 : E) ((R : ℝ) + 1) := by
    simpa [Metric.mem_ball, dist_zero_right] using (by linarith : ‖q.2.2‖ < (R : ℝ) + 1)
  have hqU : q ∈ U := ⟨⟨hq.1, by linarith⟩, ⟨trivial, hR1⟩⟩
  have hU_sub : U ⊆ Cyl :=
    Set.prod_mono Set.Ioo_subset_Ioc_self (Set.prod_mono Subset.rfl Metric.ball_subset_closedBall)
  exact ⟨Cyl, mem_nhdsWithin_of_mem_nhds (mem_of_superset (hU_open.mem_nhds hqU) hU_sub), h T R⟩

/-- A measurable nonnegative spacetime density $f$ with bounded velocity second moment, locally
integrable entropy dissipation with a.e. integrable dissipation integrand, and a.e. collision
zero-set symmetry has a.e. integrable gain and loss inner integrands and locally integrable
renormalized gain and loss operators $Q^\pm(f, f) / (1 + f)$ on
$(0, \infty) \times \mathbb{R}^{2d}$. -/
theorem boltzmann_gain_loss_local_integrable_of_dissip {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {C₀ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        f q.1 q.2.1 q.2.2))
    (hf_nn : ∀ t x v, 0 ≤ f t x v)
    (hmom : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.2‖ ^ 2) * f t p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.2‖ ^ 2) * f t p.1 p.2) ≤ C₀)
    (hdiss_intOn : ∀ T : ℝ, 0 < T →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        boltzmannEntropyDissipation B (f q.1 q.2)) (Set.Ioc 0 T ×ˢ Set.univ) volume)
    (hdiss_inner : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ᵐ x ∂volume,
      Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        B (q.1.1 - q.1.2) q.2 *
          (f s x (elasticPostVel q.1.1 q.1.2 q.2) * f s x (elasticPostVelStar q.1.1 q.1.2 q.2) -
            f s x q.1.1 * f s x q.1.2) *
          Real.log ((f s x (elasticPostVel q.1.1 q.1.2 q.2) *
              f s x (elasticPostVelStar q.1.1 q.1.2 q.2)) /
            (f s x q.1.1 * f s x q.1.2)))
        ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hzero : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ᵐ x ∂volume,
      ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
        0 < B (q.1.1 - q.1.2) q.2 →
          (f s x (elasticPostVel q.1.1 q.1.2 q.2) *
              f s x (elasticPostVelStar q.1.1 q.1.2 q.2) = 0 ↔
            f s x q.1.1 * f s x q.1.2 = 0)) :
    (∀ᵐ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      Integrable (boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2)
        (volume.prod (sphereSurfaceMeasure d))) ∧
    (∀ᵐ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      Integrable (boltzmannLossInnerIntegrand B (f q.1 q.2.1) q.2.2) volume) ∧
    LocallyIntegrableOn
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        boltzmannGainOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
    LocallyIntegrableOn
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        boltzmannLossOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let G : ℝ × (E × E) → ℝ≥0∞ := fun q ↦
    ∫⁻ vStar : E, ∫⁻ ω,
      ENNReal.ofReal (boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2 (vStar, ω) /
        (1 + f q.1 q.2.1 q.2.2)) ∂sphereSurfaceMeasure d
  have hGain_inner_meas : ∀ q : ℝ × (E × E),
      Measurable (boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2) := fun q ↦ by
    have hfq : Measurable (f q.1 q.2.1) :=
      hf_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hp1 : Continuous (fun p : E × E ↦ elasticPostVel q.2.2 p.1 p.2) := by
      simp only [elasticPostVel_apply]; fun_prop
    have hp2 : Continuous (fun p : E × E ↦ elasticPostVelStar q.2.2 p.1 p.2) := by
      simp only [elasticPostVelStar_apply]; fun_prop
    have hmB : Measurable (fun p : E × E ↦ B (q.2.2 - p.1) p.2) :=
      hB.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
    exact (hmB.mul (hfq.comp hp1.measurable)).mul (hfq.comp hp2.measurable)
  have hG_meas : Measurable G := measurable_boltzmannGain_div_lintegral hB.measurable hf_meas
  have hGain_cyl : ∀ T R : ℕ,
      (∀ᵐ q ∂volume.restrict (Set.Ioc (0 : ℝ) ((T : ℝ) + 1) ×ˢ
          (Set.univ ×ˢ Metric.closedBall (0 : E) ((R : ℝ) + 1))),
        Integrable (boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2)
          (volume.prod (sphereSurfaceMeasure d))) ∧
      IntegrableOn (fun q : ℝ × (E × E) ↦
          boltzmannGainOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2))
        (Set.Ioc (0 : ℝ) ((T : ℝ) + 1) ×ˢ
          (Set.univ ×ˢ Metric.closedBall (0 : E) ((R : ℝ) + 1)))
        volume := fun T R ↦ by
    have hT : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have hR : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    have hG_fin := boltzmann_gain_cylinder_lintegral_lt_top hB hR hf_meas hf_nn hmom
      (hdiss_intOn _ hT) hdiss_inner hzero
    refine ⟨?_, ?_⟩
    · refine (ae_lt_top hG_meas hG_fin.ne).mono fun q hq ↦ ?_
      refine ⟨(hGain_inner_meas q).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      let c : ℝ := 1 + f q.1 q.2.1 q.2.2
      have hc_pos : 0 < c := by dsimp only [c]; linarith [hf_nn q.1 q.2.1 q.2.2]
      have hm_div : Measurable (fun p : E × E ↦
          ENNReal.ofReal (boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2 p / c)) :=
        ENNReal.continuous_ofReal.measurable.comp ((hGain_inner_meas q).div_const c)
      have heq : (∫⁻ p : E × E, ‖boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2 p‖ₑ
            ∂(volume.prod (sphereSurfaceMeasure d))) =
          ENNReal.ofReal c * G q := by
        have hrew :
            (fun p : E × E ↦ ‖boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2 p‖ₑ) =
            fun p : E × E ↦ ENNReal.ofReal c *
              ENNReal.ofReal (boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2 p / c) := by
          ext p
          have hnn : 0 ≤ boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2 p :=
            mul_nonneg (mul_nonneg (hB.nonneg _ _) (hf_nn _ _ _)) (hf_nn _ _ _)
          rw [Real.eNorm_eq_ofReal hnn, ← ENNReal.ofReal_mul hc_pos.le,
            mul_div_cancel₀ _ hc_pos.ne']
        rw [hrew, lintegral_const_mul _ hm_div, lintegral_prod _ hm_div.aemeasurable]
      rw [heq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq
    · have hm : Measurable (fun q : ℝ × (E × E) ↦
          boltzmannGainOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2)) :=
        (measurable_boltzmannGainOp_param hB.measurable hf_meas).1.div
          (measurable_const.add hf_meas)
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (lintegral_mono fun q ↦ ?_) hG_fin
      have hden_pos : 0 < 1 + f q.1 q.2.1 q.2.2 := by linarith [hf_nn q.1 q.2.1 q.2.2]
      have hinner_nn : ∀ vStar ω : E,
          0 ≤ boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2 (vStar, ω) /
            (1 + f q.1 q.2.1 q.2.2) := fun vStar ω ↦
        div_nonneg (mul_nonneg (mul_nonneg (hB.nonneg _ _) (hf_nn _ _ _)) (hf_nn _ _ _))
          hden_pos.le
      have hQ_eq : boltzmannGainOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2) =
          ∫ vStar : E, ∫ ω, boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2 (vStar, ω) /
            (1 + f q.1 q.2.1 q.2.2) ∂sphereSurfaceMeasure d := by
        rw [boltzmannGainOp_apply, ← integral_div]
        refine integral_congr_ae (Eventually.of_forall fun vStar ↦ ?_)
        dsimp only
        rw [← integral_div]
        rfl
      rw [hQ_eq, Real.eNorm_eq_ofReal (integral_nonneg fun vStar ↦ integral_nonneg fun ω ↦
        hinner_nn vStar ω)]
      refine (ofReal_integral_le_lintegral_ofReal (Eventually.of_forall fun vStar ↦
        integral_nonneg fun ω ↦ hinner_nn vStar ω)).trans ?_
      exact lintegral_mono fun vStar ↦
        ofReal_integral_le_lintegral_ofReal (Eventually.of_forall fun ω ↦ hinner_nn vStar ω)
  have hLoss_cyl : ∀ T R : ℕ,
      (∀ᵐ q ∂volume.restrict (Set.Ioc (0 : ℝ) ((T : ℝ) + 1) ×ˢ
          (Set.univ ×ˢ Metric.closedBall (0 : E) ((R : ℝ) + 1))),
        Integrable (boltzmannLossInnerIntegrand B (f q.1 q.2.1) q.2.2) volume) ∧
      IntegrableOn (fun q : ℝ × (E × E) ↦
          boltzmannLossOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2))
        (Set.Ioc (0 : ℝ) ((T : ℝ) + 1) ×ˢ
          (Set.univ ×ˢ Metric.closedBall (0 : E) ((R : ℝ) + 1)))
        volume := fun T R ↦
    boltzmann_loss_cylinder_bounds hB (by positivity) hf_meas hf_nn hmom
  exact ⟨ae_Ioi_univ_of_cylinders fun T R ↦ (hGain_cyl T R).1,
    ae_Ioi_univ_of_cylinders fun T R ↦ (hLoss_cyl T R).1,
    locallyIntegrableOn_Ioi_univ_of_cylinders fun T R ↦ (hGain_cyl T R).2,
    locallyIntegrableOn_Ioi_univ_of_cylinders fun T R ↦ (hLoss_cyl T R).2⟩

end GainLossLocalIntegrability

end MeasureTheory
