module

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.Flow.BowenPotential.Pressure
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.BrinKatokEntropy
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicEntropyDisintegration
import PaperLib.Dynamics.TopologicalEntropy.Metric

/-!
# Continuous-Time Brin–Katok Local Entropy Theorem for Ergodic Flows

This module establishes the continuous-time Brin–Katok local entropy theorem for ergodic
continuous $\mu$-preserving flows $\Phi : \mathbb{R} \times X \to X$ on compact metric Borel
probability spaces: for $\mu$-almost every $x \in X$, the exponential decay rate of continuous-time
Bowen ball measures $\mu(B_t^\Phi(x, \varepsilon))$ converges as $\varepsilon \to 0^+$ to the
time-one Kolmogorov–Sinai entropy $h_\mu(\Phi_1)$, both in $\mathbb{R}_{\ge 0} \cup \{\infty\}$
and in $\mathbb{R}$ when $h_\mu(\Phi_1) < \infty$, with super-exponential decay when
$h_\mu(\Phi_1) = \infty$.

All results are proved under standard Lean axioms.

## Main results

- `PaperLib.MeasureTheory.IsErgodicSemiflow.ae_tendsto_liminf_flowBowenBall_kolmogorovSinaiEntropy`
  and
  `PaperLib.MeasureTheory.IsErgodicSemiflow.ae_tendsto_limsup_flowBowenBall_kolmogorovSinaiEntropy`:
  in $[0, \infty]$, $\lim_{\varepsilon \to 0^+} \liminf_{t \to \infty}$ and
  $\lim_{\varepsilon \to 0^+} \limsup_{t \to \infty}$ of $t^{-1}(-\log \mu(B_t^\Phi(x,
  \varepsilon)))$ both equal $h_\mu(\Phi_1)$ for $\mu$-a.e. $x$.
- `PaperLib.MeasureTheory.IsErgodicSemiflow.ae_tendsto_real_flowBowenBall_of_lt_top`:
  real-valued limits when $h_\mu(\Phi_1) < \infty$.
- `PaperLib.MeasureTheory.IsErgodicSemiflow.ae_eventually_flowBowenBall_le_exp_of_eq_top`:
  super-exponential Bowen ball decay $\mu(B_t^\Phi(x, \varepsilon)) \le e^{-M t}$ when
  $h_\mu(\Phi_1) = \infty$.

## References

- M. Brin and A. Katok, *On local entropy*, in *Geometric Dynamics*, Lecture Notes in Mathematics,
  Vol. 1007, Springer, 1983, doi:10.1007/bfb0061408.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, doi:10.1017/cbo9780511809187.
- T. Downarowicz, *Entropy in Dynamical Systems*, Cambridge University Press, 2011,
  doi:10.1017/cbo9780511976155.
- P. Walters, *An Introduction to Ergodic Theory*, Springer-Verlag, New York, 1982,
  doi:10.1007/978-1-4612-5775-2.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace PaperLib.MeasureTheory

section FlowHelpers

private lemma tendsto_nhdsWithin_Ioi_of_antitone_EReal {f : ℝ → EReal} (hf : Antitone f) :
    Tendsto f (𝓝[>] 0) (𝓝 (⨆ (ε : ℝ) (_ : 0 < ε), f ε)) := by
  simpa only [sSup_image, Set.mem_Ioi] using hf.tendsto_nhdsGT 0

private lemma tendsto_limsup_nhdsGT_of_tendsto_liminf {f g : ℝ → EReal} {L : EReal}
    (hf_lim : Tendsto f (𝓝[>] 0) (𝓝 L)) (hfg : ∀ ε : ℝ, 0 < ε → f ε ≤ g ε)
    (hg_anti : Antitone g) (hg_sup : (⨆ (ε : ℝ) (_ : 0 < ε), g ε) ≤ L) :
    Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have hle : L ≤ ⨆ (ε : ℝ) (_ : 0 < ε), g ε := by
    refine le_of_tendsto_of_tendsto hf_lim (tendsto_nhdsWithin_Ioi_of_antitone_EReal hg_anti) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε; exact hfg ε hε
  simpa only [le_antisymm hg_sup hle] using tendsto_nhdsWithin_Ioi_of_antitone_EReal hg_anti

private lemma eventually_Ioo_of_tendsto_nhdsGT_EReal {f : ℝ → EReal} {L b : EReal}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 L)) (hLb : L < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ, f ε < b := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp ((tendsto_order.mp hf).2 b hLb)
  exact ⟨δ, hδ_pos, fun ε hε ↦ hδ
    ⟨by simpa [Real.dist_eq, abs_of_pos hε.1] using hε.2, hε.1⟩⟩

private lemma eventually_Ioo_gt_of_tendsto_nhdsGT_EReal {f : ℝ → EReal} {L a : EReal}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 L)) (haL : a < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ, a < f ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp ((tendsto_order.mp hf).1 a haL)
  exact ⟨δ, hδ_pos, fun ε hε ↦ hδ
    ⟨by simpa [Real.dist_eq, abs_of_pos hε.1] using hε.2, hε.1⟩⟩

private lemma tendsto_liminf_real_of_coe {g : ℝ → ℝ → ℝ} {L c₁ c₂ : ℝ}
    (hbdd : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in atTop, c₁ ≤ g ε t ∧ g ε t ≤ c₂)
    (hlim : Tendsto (fun ε : ℝ ↦ Filter.liminf (fun t : ℝ ↦ (g ε t : EReal)) atTop)
      (𝓝[>] 0) (𝓝 (L : EReal))) :
    Tendsto (fun ε : ℝ ↦ Filter.liminf (g ε) atTop) (𝓝[>] 0) (𝓝 L) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨m, ham, hmL⟩ := exists_between ha
    filter_upwards [hbdd, (tendsto_order.mp hlim).1 _ (EReal.coe_lt_coe_iff.mpr hmL)] with
      ε hbε hε
    have hev : ∀ᶠ t : ℝ in atTop, m ≤ g ε t :=
      (eventually_lt_of_lt_liminf hε).mono fun _ ht ↦ (EReal.coe_lt_coe_iff.mp ht).le
    exact ham.trans_le (le_liminf_of_le
      ⟨c₂, fun (u : ℝ) (hu : ∀ᶠ t : ℝ in atTop, u ≤ g ε t) ↦
        let ⟨_, h1, h2⟩ := (hbε.and hu).exists; h2.trans h1.2⟩ hev)
  · obtain ⟨m₁, hLm1, hm1b⟩ := exists_between hb
    filter_upwards [hbdd, (tendsto_order.mp hlim).2 _ (EReal.coe_lt_coe_iff.mpr hLm1)] with
      ε hbε hε
    by_contra hnot; push Not at hnot
    have hev : ∀ᶠ t : ℝ in atTop, (m₁ : EReal) ≤ (g ε t : EReal) :=
      (eventually_lt_of_lt_liminf (hm1b.trans_le hnot)
        (hu := ⟨c₁, hbε.mono fun _ h ↦ h.1⟩)).mono fun _ ht ↦ by exact_mod_cast ht.le
    exact not_lt_of_ge (le_liminf_of_le (by isBoundedDefault) hev) hε

private lemma tendsto_limsup_real_of_coe {g : ℝ → ℝ → ℝ} {L c₁ c₂ : ℝ}
    (hbdd : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in atTop, c₁ ≤ g ε t ∧ g ε t ≤ c₂)
    (hlim : Tendsto (fun ε : ℝ ↦ Filter.limsup (fun t : ℝ ↦ (g ε t : EReal)) atTop)
      (𝓝[>] 0) (𝓝 (L : EReal))) :
    Tendsto (fun ε : ℝ ↦ Filter.limsup (g ε) atTop) (𝓝[>] 0) (𝓝 L) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨m₁, ham1, hm1L⟩ := exists_between ha
    filter_upwards [hbdd, (tendsto_order.mp hlim).1 _ (EReal.coe_lt_coe_iff.mpr hm1L)] with
      ε hbε hε
    by_contra hnot; push Not at hnot
    have hev : ∀ᶠ t : ℝ in atTop, (g ε t : EReal) ≤ (m₁ : EReal) :=
      (eventually_lt_of_limsup_lt (hnot.trans_lt ham1)
        (hu := ⟨c₂, hbε.mono fun _ h ↦ h.2⟩)).mono fun _ ht ↦ by exact_mod_cast ht.le
    exact not_lt_of_ge (limsup_le_of_le (by isBoundedDefault) hev) hε
  · obtain ⟨m, hLm, hmb⟩ := exists_between hb
    filter_upwards [hbdd, (tendsto_order.mp hlim).2 _ (EReal.coe_lt_coe_iff.mpr hLm)] with
      ε hbε hε
    have hev : ∀ᶠ t : ℝ in atTop, g ε t ≤ m :=
      (eventually_lt_of_limsup_lt hε).mono fun _ ht ↦ (EReal.coe_lt_coe_iff.mp ht).le
    exact (limsup_le_of_le
      ⟨c₁, fun (u : ℝ) (hu : ∀ᶠ t : ℝ in atTop, g ε t ≤ u) ↦
        let ⟨_, h1, h2⟩ := (hbε.and hu).exists; h1.1.trans h2⟩ hev).trans_lt hmb

private lemma tendsto_coe_add_one_div (c : ℝ) :
    Tendsto (fun m : ℕ ↦ ((c + 1 / ((m : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 ((c : ℝ) : EReal)) :=
  EReal.tendsto_coe.mpr <| by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma tendsto_coe_sub_one_div (c : ℝ) :
    Tendsto (fun m : ℕ ↦ ((c - 1 / ((m : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 ((c : ℝ) : EReal)) :=
  EReal.tendsto_coe.mpr <| by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma antitone_flowBowenBall_rate {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Φ : Flow ℝ X) (μ : Measure X) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    Antitone fun ε : ℝ ↦ ENNReal.log (μ (Dynamics.flowBowenBall Φ t x ε))⁻¹ / (t : EReal) :=
  fun _ _ hε ↦ EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr ht)
    (ENNReal.log_monotone (ENNReal.inv_le_inv.mpr (measure_mono fun _ hy ↦
      (Dynamics.mem_flowBowenBall_iff.mp hy).trans_le hε)))

private lemma ennreal_log_inv_eq_coe_neg_log {x : ℝ≥0∞} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ENNReal.log x⁻¹ = ((-Real.log x.toReal : ℝ) : EReal) := by
  rw [ENNReal.log_inv, ENNReal.log_pos_real hx0.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hx1),
    ← EReal.coe_neg]

end FlowHelpers

section FlowBrinKatok

private lemma flow_nat_eq_iterate_one {X : Type*} [TopologicalSpace X] (Φ : Flow ℝ X) :
    ∀ (k : ℕ) (x : X), Φ (k : ℝ) x = (Φ 1)^[k] x
  | 0, x => by simp
  | k + 1, x => by
    rw [Nat.cast_succ, add_comm, Φ.map_add, flow_nat_eq_iterate_one Φ k x,
      Function.iterate_succ_apply']

private lemma flowBowenBall_subset_bowenBall_one {X : Type*} [PseudoMetricSpace X]
    (Φ : Flow ℝ X) (n : ℕ) (x : X) (ε : ℝ) :
    Dynamics.flowBowenBall Φ (n : ℝ) x ε ⊆ Dynamics.bowenBall (Φ 1) n x ε := by
  intro y hy k hk
  have hk_mem : (k : ℝ) ∈ Set.Icc (0 : ℝ) (max (n : ℝ) 0) :=
    ⟨Nat.cast_nonneg k, (Nat.cast_le.mpr hk.le).trans (le_max_left _ _)⟩
  rw [← flow_nat_eq_iterate_one Φ k y, ← flow_nat_eq_iterate_one Φ k x, dist_comm]
  exact (Dynamics.dist_le_flowBowenDist Φ hk_mem x y).trans_lt
    (Dynamics.mem_flowBowenBall_iff.mp hy)

private lemma exists_delta_bowenBall_one_subset_flowBowenBall
    {X : Type*} [MetricSpace X] [CompactSpace X] (Φ : Flow ℝ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (x : X),
      Dynamics.bowenBall (Φ 1) (n + 1) x δ ⊆ Dynamics.flowBowenBall Φ ((n + 1 : ℕ) : ℝ) x ε := by
  -- Step 1: Extract a uniform-continuity modulus for Φ on the compact domain [0, 1] × X.
  have huc : UniformContinuousOn (fun p : ℝ × X ↦ Φ p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous Φ.cont'.continuousOn
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min (δ' / 2) (ε / 2), lt_min (half_pos hδ'_pos) (half_pos hε), fun n x y hy ↦ ?_⟩
  rw [Dynamics.mem_flowBowenBall_iff, Dynamics.flowBowenDist_eq_sSup_Icc Φ (Nat.cast_nonneg _)]
  have hne : ((fun t : ℝ ↦ dist (Φ t x) (Φ t y)) '' Set.Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ)).Nonempty :=
    (Set.nonempty_Icc.mpr (Nat.cast_nonneg _)).image _
  -- Step 2: Bound dist (Φ t x) (Φ t y) at any t ∈ [0, n + 1] via k = min ⌊t⌋₊ n.
  refine (csSup_le hne ?_).trans_lt (half_lt_self hε); rintro _ ⟨t, ht, rfl⟩
  let k : ℕ := min ⌊t⌋₊ n
  have hk_lt : k < n + 1 := Nat.lt_succ_of_le (min_le_right _ _)
  have hk_le_t : (k : ℝ) ≤ t := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le ht.1)
  have ht_sub_le : t - (k : ℝ) ≤ 1 := by
    dsimp only [k]; rcases le_total ⌊t⌋₊ n with hle | hge
    · rw [min_eq_left hle]; linarith [Nat.lt_floor_add_one t]
    · rw [min_eq_right hge]
      have ht_le := ht.2; push_cast at ht_le; linarith
  have hdist_prod : dist (t - (k : ℝ), (Φ 1)^[k] x) (t - (k : ℝ), (Φ 1)^[k] y) < δ' := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
    have hbk := Dynamics.mem_bowenBall_iff.mp hy k hk_lt
    exact lt_trans hbk ((min_le_left _ _).trans_lt (half_lt_self hδ'_pos))
  have h1 := hδ' (t - (k : ℝ), (Φ 1)^[k] x) ⟨⟨sub_nonneg.mpr hk_le_t, ht_sub_le⟩, trivial⟩
    (t - (k : ℝ), (Φ 1)^[k] y) ⟨⟨sub_nonneg.mpr hk_le_t, ht_sub_le⟩, trivial⟩ hdist_prod
  have hshift (z : X) : Φ (t - (k : ℝ)) ((Φ 1)^[k] z) = Φ t z := by
    rw [← flow_nat_eq_iterate_one Φ k z, ← Φ.map_add, sub_add_cancel]
  rw [hshift x, hshift y] at h1; exact h1.le

private lemma tendsto_nat_floor_div_self :
    Tendsto (fun t : ℝ ↦ (⌊t⌋₊ : ℝ) / t) atTop (𝓝 1) := by
  refine tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) (g := fun t : ℝ ↦ 1 / t) ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [Real.dist_eq, abs_of_nonpos]
  · have hsub1 : 1 - (⌊t⌋₊ : ℝ) / t = (t - (⌊t⌋₊ : ℝ)) / t := by rw [sub_div, div_self ht.ne']
    rw [neg_sub, hsub1]; have := Nat.lt_floor_add_one t
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  · rw [sub_nonpos, div_le_one ht]; exact Nat.floor_le ht.le

private lemma le_liminf_flowBowenBall_of_le_liminf_bowenBall
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Φ : Flow ℝ X) (μ : Measure X) (x : X) (ε C : ℝ)
    (hC : ((C : ℝ) : EReal) ≤ Filter.liminf (fun n : ℕ ↦
        ENNReal.log (μ (Dynamics.bowenBall (Φ 1) n x ε))⁻¹ / (n : EReal)) atTop) :
    ((C : ℝ) : EReal) ≤ Filter.liminf (fun t : ℝ ↦
        ENNReal.log (μ (Dynamics.flowBowenBall Φ t x ε))⁻¹ / (t : EReal)) atTop := by
  refine le_of_tendsto' (tendsto_coe_sub_one_div C) fun m ↦ ?_
  let C' : ℝ := C - 1 / ((m : ℝ) + 1)
  let C'' : ℝ := C - 1 / (2 * ((m : ℝ) + 1))
  have hlt_C : (C'' : EReal) < (C : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by linarith [show 0 < 1 / (2 * ((m : ℝ) + 1)) by positivity])
  have hev_n := eventually_lt_of_lt_liminf (hlt_C.trans_le hC)
  have hC'_lt_C'' : C' < C'' := by
    have : (1 : ℝ) / (2 * ((m : ℝ) + 1)) < 1 / ((m : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  have hlim_ratio : Tendsto (fun t : ℝ ↦ ((⌊t⌋₊ : ℝ) / t) * C'') atTop (𝓝 C'') := by
    simpa only [one_mul] using tendsto_nat_floor_div_self.mul_const C''
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [tendsto_nat_floor_atTop.eventually hev_n,
    tendsto_nat_floor_atTop.eventually (eventually_ge_atTop 1), eventually_gt_atTop (0 : ℝ),
    hlim_ratio.eventually (lt_mem_nhds hC'_lt_C'')] with t hnt hn1 ht_pos hrat
  have hn_coe : ((⌊t⌋₊ : ℕ) : EReal) = ((⌊t⌋₊ : ℝ) : EReal) := by norm_cast
  rw [hn_coe] at hnt
  have h1 : (C'' : EReal) * ((⌊t⌋₊ : ℝ) : EReal) ≤
      ENNReal.log (μ (Dynamics.bowenBall (Φ 1) ⌊t⌋₊ x ε))⁻¹ :=
    (EReal.le_div_iff_mul_le (EReal.coe_pos.mpr (Nat.cast_pos.mpr hn1))
      (EReal.coe_ne_top _)).mp hnt.le
  have hsub : Dynamics.flowBowenBall Φ t x ε ⊆ Dynamics.bowenBall (Φ 1) ⌊t⌋₊ x ε := fun y hy ↦
    flowBowenBall_subset_bowenBall_one Φ ⌊t⌋₊ x ε
      ((Dynamics.flowBowenDist_mono Φ (Nat.floor_le ht_pos.le) x y).trans_lt hy)
  have h2 := ENNReal.log_monotone (ENNReal.inv_le_inv.mpr (measure_mono (μ := μ) hsub))
  have hmul_le : (C' : EReal) * (t : EReal) ≤ (C'' : EReal) * ((⌊t⌋₊ : ℝ) : EReal) := by
    rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    rw [div_mul_eq_mul_div, lt_div_iff₀ ht_pos] at hrat; linarith
  exact (EReal.le_div_iff_mul_le (EReal.coe_pos.mpr ht_pos) (EReal.coe_ne_top _)).mpr
    (hmul_le.trans (h1.trans h2))

private lemma limsup_flowBowenBall_le_of_limsup_bowenBall
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Φ : Flow ℝ X) (μ : Measure X) (x : X) {ε δ : ℝ} (U : ℝ)
    (hsub_all : ∀ (n : ℕ) (x : X),
      Dynamics.bowenBall (Φ 1) (n + 1) x δ ⊆ Dynamics.flowBowenBall Φ ((n + 1 : ℕ) : ℝ) x ε)
    (hU : Filter.limsup (fun n : ℕ ↦
      ENNReal.log (μ (Dynamics.bowenBall (Φ 1) n x δ))⁻¹ / (n : EReal)) atTop < (U : EReal)) :
    Filter.limsup (fun t : ℝ ↦
      ENNReal.log (μ (Dynamics.flowBowenBall Φ t x ε))⁻¹ / (t : EReal)) atTop ≤ (U : EReal) := by
  refine ge_of_tendsto' (tendsto_coe_add_one_div U) fun m ↦ ?_
  let U' : ℝ := U + 1 / ((m : ℝ) + 1)
  have hev_n := (tendsto_add_atTop_nat 1).eventually (eventually_lt_of_limsup_lt hU)
  have hlim_ratio : Tendsto (fun t : ℝ ↦ (((⌊t⌋₊ : ℝ) + 1) / t) * U) atTop (𝓝 U) := by
    have h1 : Tendsto (fun t : ℝ ↦ (⌊t⌋₊ : ℝ) / t + 1 / t) atTop (𝓝 1) := by
      simpa only [add_zero, id_eq] using
        tendsto_nat_floor_div_self.add (tendsto_const_nhds.div_atTop tendsto_id)
    simpa only [add_div, one_mul] using h1.mul_const U
  have hU_lt : U < U' := by dsimp [U']; linarith [show 0 < 1 / ((m : ℝ) + 1) by positivity]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [tendsto_nat_floor_atTop.eventually hev_n, eventually_gt_atTop (0 : ℝ),
    hlim_ratio.eventually (gt_mem_nhds hU_lt)] with t hnt ht_pos hrat
  have hn1_coe : (((⌊t⌋₊ + 1 : ℕ) : EReal)) = (((⌊t⌋₊ : ℝ) + 1 : ℝ) : EReal) := by norm_cast
  rw [hn1_coe] at hnt
  have h1 : ENNReal.log (μ (Dynamics.bowenBall (Φ 1) (⌊t⌋₊ + 1) x δ))⁻¹ ≤
      (((⌊t⌋₊ : ℝ) + 1 : ℝ) : EReal) * (U : EReal) :=
    (EReal.div_le_iff_le_mul (EReal.coe_pos.mpr (by positivity : (0 : ℝ) < (⌊t⌋₊ : ℝ) + 1))
      (EReal.coe_ne_top _)).mp hnt.le
  have hsub : Dynamics.bowenBall (Φ 1) (⌊t⌋₊ + 1) x δ ⊆ Dynamics.flowBowenBall Φ t x ε :=
    fun y hy ↦ (Dynamics.flowBowenDist_mono Φ
      (by push_cast; exact (Nat.lt_floor_add_one t).le) x y).trans_lt (hsub_all ⌊t⌋₊ x hy)
  have h2 := ENNReal.log_monotone (ENNReal.inv_le_inv.mpr (measure_mono (μ := μ) hsub))
  have hmul_le : (((⌊t⌋₊ : ℝ) + 1 : ℝ) : EReal) * (U : EReal) ≤ (t : EReal) * (U' : EReal) := by
    rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    rw [div_mul_eq_mul_div, div_lt_iff₀ ht_pos] at hrat; linarith
  exact (EReal.div_le_iff_le_mul (EReal.coe_pos.mpr ht_pos) (EReal.coe_ne_top _)).mpr
    (h2.trans (h1.trans hmul_le))

private lemma iSup_limsup_flowBowenBall_le_of_tendsto
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    (Φ : Flow ℝ X) (μ : Measure X) (x : X)
    (hdisc_sup : Tendsto (fun ε : ℝ ↦
      Filter.limsup (fun n : ℕ ↦
        ENNReal.log (μ (Dynamics.bowenBall (Φ 1) n x ε))⁻¹ / (n : EReal)) atTop)
      (𝓝[>] 0) (𝓝 ((kolmogorovSinaiEntropy (Φ 1) μ : ℝ≥0∞) : EReal))) :
    (⨆ (ε : ℝ) (_ : 0 < ε), Filter.limsup (fun t : ℝ ↦
        ENNReal.log (μ (Dynamics.flowBowenBall Φ t x ε))⁻¹ / (t : EReal)) atTop) ≤
      ((kolmogorovSinaiEntropy (Φ 1) μ : ℝ≥0∞) : EReal) := by
  refine iSup₂_le fun ε hε ↦ ?_
  rcases eq_top_or_lt_top (kolmogorovSinaiEntropy (Φ 1) μ) with htop | hfin
  · rw [htop, EReal.coe_ennreal_top]; exact le_top
  · rw [← EReal.coe_ennreal_toReal hfin.ne] at hdisc_sup ⊢
    let hR : ℝ := (kolmogorovSinaiEntropy (Φ 1) μ).toReal
    refine ge_of_tendsto' (tendsto_coe_add_one_div hR) fun m ↦ ?_
    obtain ⟨δ, hδ_pos, hsub_all⟩ := exists_delta_bowenBall_one_subset_flowBowenBall Φ hε
    have hlt : (hR : EReal) < ((hR + 1 / ((m : ℝ) + 1) : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by linarith [show 0 < 1 / ((m : ℝ) + 1) by positivity])
    obtain ⟨δ', hδ'_pos, hδ'⟩ := eventually_Ioo_of_tendsto_nhdsGT_EReal hdisc_sup hlt
    let η : ℝ := min (δ' / 2) δ
    have hη_pos : 0 < η := lt_min (half_pos hδ'_pos) hδ_pos
    have hη_lt := hδ' η ⟨hη_pos, (min_le_left _ _).trans_lt (half_lt_self hδ'_pos)⟩
    refine limsup_flowBowenBall_le_of_limsup_bowenBall Φ μ x _ (fun n y ↦
      Set.Subset.trans (show Dynamics.bowenBall (Φ 1) (n + 1) y η ⊆
        Dynamics.bowenBall (Φ 1) (n + 1) y δ from fun z hz k hk ↦
          lt_of_lt_of_le (hz k hk) (min_le_right _ _)) (hsub_all n y)) hη_lt

/-- **Continuous-time Brin–Katok local entropy theorem (lower growth rate)**:
$\lim_{\varepsilon \to 0^+} \liminf_{t \to \infty} \frac{-\log \mu(B_t^\Phi(x, \varepsilon))}{t}
= h_\mu(\Phi_1)$ for $\mu$-a.e. $x$. -/
theorem IsErgodicSemiflow.ae_tendsto_liminf_flowBowenBall_kolmogorovSinaiEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Φ : Flow ℝ X}
    (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) (herg : IsErgodicSemiflow Φ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun ε : ℝ ↦ Filter.liminf (fun t : ℝ ↦
          ENNReal.log (μ (Dynamics.flowBowenBall Φ t x ε))⁻¹ / (t : EReal)) atTop)
      (𝓝[>] 0) (𝓝 ((kolmogorovSinaiEntropy (Φ 1) μ : ℝ≥0∞) : EReal)) := by
  filter_upwards [(hmp 1).ae_tendsto_liminf_bowenBall_kolmogorovSinaiEntropy,
    (hmp 1).ae_tendsto_limsup_bowenBall_kolmogorovSinaiEntropy,
    herg.ae_kolmogorovSinaiEntropy_ergodicComponent_eq hmp] with x hdisc_inf hdisc_sup hks
  rw [hks] at hdisc_inf hdisc_sup; let F_inf : ℝ → EReal := fun ε ↦ Filter.liminf (fun t : ℝ ↦
    ENNReal.log (μ (Dynamics.flowBowenBall Φ t x ε))⁻¹ / (t : EReal)) atTop
  have hanti : Antitone F_inf := fun _ _ hε ↦ liminf_le_liminf <|
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ antitone_flowBowenBall_rate Φ μ x ht hε
  have hle_inf : ((kolmogorovSinaiEntropy (Φ 1) μ : ℝ≥0∞) : EReal) ≤
      ⨆ (ε : ℝ) (_ : 0 < ε), F_inf ε := by
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    obtain ⟨C, haC, hCa⟩ := EReal.exists_between_coe_real ha
    obtain ⟨δ', hδ'_pos, hδ'⟩ := eventually_Ioo_gt_of_tendsto_nhdsGT_EReal hdisc_inf hCa
    have hε_pos : 0 < δ' / 2 := half_pos hδ'_pos
    have hC_lt := hδ' (δ' / 2) ⟨hε_pos, half_lt_self hδ'_pos⟩
    calc a ≤ (C : EReal) := haC.le
      _ ≤ F_inf (δ' / 2) :=
          le_liminf_flowBowenBall_of_le_liminf_bowenBall Φ μ x (δ' / 2) C hC_lt.le
      _ ≤ ⨆ (ε : ℝ) (_ : 0 < ε), F_inf ε :=
          le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦ F_inf ε) (δ' / 2) hε_pos
  have heq : (⨆ (ε : ℝ) (_ : 0 < ε), F_inf ε) =
      ((kolmogorovSinaiEntropy (Φ 1) μ : ℝ≥0∞) : EReal) :=
    le_antisymm ((iSup₂_mono fun _ _ ↦ liminf_le_limsup).trans
      (iSup_limsup_flowBowenBall_le_of_tendsto Φ μ x hdisc_sup)) hle_inf
  simpa only [heq] using tendsto_nhdsWithin_Ioi_of_antitone_EReal hanti

/-- **Continuous-time Brin–Katok local entropy theorem (upper growth rate)**:
$\lim_{\varepsilon \to 0^+} \limsup_{t \to \infty} \frac{-\log \mu(B_t^\Phi(x, \varepsilon))}{t}
= h_\mu(\Phi_1)$ for $\mu$-a.e. $x$. -/
theorem IsErgodicSemiflow.ae_tendsto_limsup_flowBowenBall_kolmogorovSinaiEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Φ : Flow ℝ X}
    (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) (herg : IsErgodicSemiflow Φ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun ε : ℝ ↦ Filter.limsup (fun t : ℝ ↦
          ENNReal.log (μ (Dynamics.flowBowenBall Φ t x ε))⁻¹ / (t : EReal)) atTop)
      (𝓝[>] 0) (𝓝 ((kolmogorovSinaiEntropy (Φ 1) μ : ℝ≥0∞) : EReal)) := by
  filter_upwards [IsErgodicSemiflow.ae_tendsto_liminf_flowBowenBall_kolmogorovSinaiEntropy hmp herg,
    (hmp 1).ae_tendsto_limsup_bowenBall_kolmogorovSinaiEntropy,
    herg.ae_kolmogorovSinaiEntropy_ergodicComponent_eq hmp] with x hlim_inf hdisc_sup hks
  rw [hks] at hdisc_sup
  refine tendsto_limsup_nhdsGT_of_tendsto_liminf hlim_inf (fun _ _ ↦ liminf_le_limsup)
    (fun _ _ hε ↦ limsup_le_limsup <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ antitone_flowBowenBall_rate Φ μ x ht hε)
    (iSup_limsup_flowBowenBall_le_of_tendsto Φ μ x hdisc_sup)

/-- **Real-valued continuous-time Brin–Katok local entropy theorem when $h_\mu(\Phi_1) <
\infty$**:
for $\mu$-a.e. $x$, both $\lim_{\varepsilon \to 0^+} \liminf_{t \to \infty}$ and $\limsup_{t \to
\infty}$ of $\frac{-\log \mu(B_t^\Phi(x, \varepsilon))}{t}$ equal
$(h_\mu(\Phi_1)).\mathrm{toReal}$. -/
theorem IsErgodicSemiflow.ae_tendsto_real_flowBowenBall_of_lt_top
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Φ : Flow ℝ X}
    (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) (herg : IsErgodicSemiflow Φ μ)
    (hfin : kolmogorovSinaiEntropy (Φ 1) μ < ⊤) :
    ∀ᵐ x ∂μ, Tendsto (fun ε : ℝ ↦ Filter.liminf (fun t : ℝ ↦
          -Real.log (μ.real (Dynamics.flowBowenBall Φ t x ε)) / t) atTop)
      (𝓝[>] 0) (𝓝 (kolmogorovSinaiEntropy (Φ 1) μ).toReal) ∧
        Tendsto (fun ε : ℝ ↦ Filter.limsup (fun t : ℝ ↦
          -Real.log (μ.real (Dynamics.flowBowenBall Φ t x ε)) / t) atTop)
      (𝓝[>] 0) (𝓝 (kolmogorovSinaiEntropy (Φ 1) μ).toReal) := by
  filter_upwards [IsErgodicSemiflow.ae_tendsto_liminf_flowBowenBall_kolmogorovSinaiEntropy hmp herg,
    IsErgodicSemiflow.ae_tendsto_limsup_flowBowenBall_kolmogorovSinaiEntropy hmp herg] with
    x hlim_inf hlim_sup
  let hR : ℝ := (kolmogorovSinaiEntropy (Φ 1) μ).toReal
  rw [← EReal.coe_ennreal_toReal hfin.ne] at hlim_inf hlim_sup
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := eventually_Ioo_of_tendsto_nhdsGT_EReal hlim_sup
    (EReal.coe_lt_coe_iff.mpr (lt_add_one hR))
  have hev_bound : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ᶠ t : ℝ in atTop,
      ((-Real.log (μ.real (Dynamics.flowBowenBall Φ t x ε)) / t : ℝ) : EReal) =
        ENNReal.log (μ (Dynamics.flowBowenBall Φ t x ε))⁻¹ / (t : EReal) ∧
      0 ≤ -Real.log (μ.real (Dynamics.flowBowenBall Φ t x ε)) / t ∧
      -Real.log (μ.real (Dynamics.flowBowenBall Φ t x ε)) / t ≤ hR + 1 := by
    intro ε hε; filter_upwards [eventually_lt_of_limsup_lt (hε₀ ε hε),
      eventually_gt_atTop (0 : ℝ)] with t ht_lt ht_pos
    have htop_div : (⊤ : EReal) / (t : EReal) = ⊤ :=
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht_pos) (EReal.coe_ne_top _)
    have hball_pos : 0 < μ (Dynamics.flowBowenBall Φ t x ε) := pos_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, ENNReal.inv_zero, ENNReal.log_top, htop_div] at ht_lt; exact not_lt_of_ge le_top ht_lt
    have hball_le1 : μ (Dynamics.flowBowenBall Φ t x ε) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have heq : ((-Real.log (μ.real (Dynamics.flowBowenBall Φ t x ε)) / t : ℝ) : EReal) =
        ENNReal.log (μ (Dynamics.flowBowenBall Φ t x ε))⁻¹ / (t : EReal) := by
      rw [Measure.real, ennreal_log_inv_eq_coe_neg_log hball_pos hball_le1, EReal.coe_div]
    have hnonneg : 0 ≤ -Real.log (μ.real (Dynamics.flowBowenBall Φ t x ε)) / t := div_nonneg
      (neg_nonneg.mpr (Real.log_nonpos (ENNReal.toReal_pos hball_pos.ne' (measure_ne_top μ _)).le
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hball_le1)))) ht_pos.le
    refine ⟨heq, hnonneg, EReal.coe_le_coe_iff.mp (heq ▸ ht_lt.le)⟩
  have hbdd : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in atTop,
      0 ≤ -Real.log (μ.real (Dynamics.flowBowenBall Φ t x ε)) / t ∧
      -Real.log (μ.real (Dynamics.flowBowenBall Φ t x ε)) / t ≤ hR + 1 := by
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
    exact (hev_bound ε hε).mono fun _ h ↦ h.2
  refine ⟨tendsto_liminf_real_of_coe hbdd (hlim_inf.congr' ?_),
    tendsto_limsup_real_of_coe hbdd (hlim_sup.congr' ?_)⟩
  · filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
    exact liminf_congr ((hev_bound ε hε).mono fun _ h ↦ h.1.symm)
  · filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
    exact limsup_congr ((hev_bound ε hε).mono fun _ h ↦ h.1.symm)

/-- **Super-exponential Bowen ball decay when $h_\mu(\Phi_1) = \infty$**:
for $\mu$-a.e. $x$ and every $M > 0$, $\mu(B_t^\Phi(x, \varepsilon)) \le e^{-M t}$ for all
sufficiently small $\varepsilon > 0$ and large $t$. -/
theorem IsErgodicSemiflow.ae_eventually_flowBowenBall_le_exp_of_eq_top
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Φ : Flow ℝ X}
    (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) (herg : IsErgodicSemiflow Φ μ)
    (htop : kolmogorovSinaiEntropy (Φ 1) μ = ⊤) :
    ∀ᵐ x ∂μ, ∀ M : ℝ, 0 < M → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ᶠ t : ℝ in atTop,
        μ (Dynamics.flowBowenBall Φ t x ε) ≤ ENNReal.ofReal (Real.exp (-M * t)) := by
  filter_upwards [IsErgodicSemiflow.ae_tendsto_liminf_flowBowenBall_kolmogorovSinaiEntropy hmp herg]
    with x hlim_inf M _
  rw [htop, EReal.coe_ennreal_top] at hlim_inf
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ :=
    eventually_Ioo_gt_of_tendsto_nhdsGT_EReal hlim_inf (EReal.coe_lt_top (M + 1))
  refine ⟨ε₁ / 2, half_pos hε₁_pos, fun ε hε_pos hε_le ↦ ?_⟩
  have hM_lt : (M : EReal) < Filter.liminf (fun t : ℝ ↦
      ENNReal.log (μ (Dynamics.flowBowenBall Φ t x ε))⁻¹ / (t : EReal)) atTop :=
    (EReal.coe_lt_coe_iff.mpr (lt_add_one M)).trans
      (hε₁ ε ⟨hε_pos, hε_le.trans_lt (half_lt_self hε₁_pos)⟩)
  filter_upwards [eventually_lt_of_lt_liminf hM_lt, eventually_gt_atTop (0 : ℝ)] with t ht_lt ht_pos
  have hmul : ((M * t : ℝ) : EReal) < ENNReal.log (μ (Dynamics.flowBowenBall Φ t x ε))⁻¹ := by
    rw [EReal.coe_mul]
    exact (EReal.lt_div_iff (EReal.coe_pos.mpr ht_pos) (EReal.coe_ne_top _)).mp ht_lt
  have hinv_ge : ENNReal.ofReal (Real.exp (M * t)) ≤ (μ (Dynamics.flowBowenBall Φ t x ε))⁻¹ := by
    by_contra hlt_inv; push Not at hlt_inv
    have hlog_le := ENNReal.log_monotone hlt_inv.le
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog_le
    exact not_lt_of_ge hlog_le hmul
  rw [← inv_inv (μ (Dynamics.flowBowenBall Φ t x ε)), neg_mul, Real.exp_neg,
    ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  exact ENNReal.inv_le_inv.mpr hinv_ge

end FlowBrinKatok

end PaperLib.MeasureTheory
