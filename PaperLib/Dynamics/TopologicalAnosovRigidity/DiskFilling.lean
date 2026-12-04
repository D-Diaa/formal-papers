module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.LeafHolonomy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Disk Filling and Convex Chart Boxes

Provides:
- `strictMonoOn_Icc_of_locally`: local-to-global strict monotonicity on compact intervals.
- `exists_disk_filling_of_loop`: filling any continuous loop in a simply connected space by a
  continuous disk `D : [0, 1]² → E`.
- `segChart`, `chartCoordS_lt_iff_of_convexBox`, `segChart_strictMono_or_strictAnti`, and
  `exists_convexBox_ball`: straight chart segments and order compatibility inside convex chart
  boxes.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 1. Local-to-global strict monotonicity and nullhomotopic disk filling -/

section DiskFilling

/-- If `g : ℝ → ℝ` is locally strictly increasing at every point of `[a, b]`, then `g` is strictly
increasing on `[a, b]`. -/
lemma strictMonoOn_Icc_of_locally {g : ℝ → ℝ} {a b : ℝ}
    (hloc : ∀ t ∈ Set.Icc a b, ∃ δ > 0,
      ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |u - t| < δ → |v - t| < δ → u < v → g u < g v) :
    StrictMonoOn g (Set.Icc a b) := by
  classical
  have hcov : Set.Icc a b ⊆ ⋃ t : Set.Icc a b, Metric.ball t.1 (hloc t.1 t.2).choose := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hloc x hx).choose_spec.1⟩
  obtain ⟨c, hc_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun t : Set.Icc a b ↦ Metric.isOpen_ball) hcov
  have hstep : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u < v → v - u < c → g u < g v := by
    intro u hu v hv huv hvc
    obtain ⟨t, ht⟩ := hleb u hu
    have hu' : u ∈ Metric.ball t.1 (hloc t.1 t.2).choose := ht (Metric.mem_ball_self hc_pos)
    have hv' : v ∈ Metric.ball t.1 (hloc t.1 t.2).choose := ht (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr huv)]; exact hvc)
    rw [Metric.mem_ball, Real.dist_eq] at hu' hv'
    exact (hloc t.1 t.2).choose_spec.2 u hu v hv hu' hv' huv
  intro u hu v hv huv
  obtain ⟨m, hm⟩ := exists_nat_gt ((v - u) / c)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let z (k : ℕ) : ℝ := u + (k : ℝ) * ((v - u) / ((m : ℝ) + 1))
  have hz_mem : ∀ k ≤ m + 1, z k ∈ Set.Icc a b := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hk
    have h0 : 0 ≤ (k : ℝ) * ((v - u) / ((m : ℝ) + 1)) :=
      mul_nonneg (Nat.cast_nonneg k) (div_nonneg (sub_nonneg.mpr huv.le) hm1_pos.le)
    have h1 : (k : ℝ) * ((v - u) / ((m : ℝ) + 1)) ≤ v - u := by
      rw [mul_div_assoc', div_le_iff₀ hm1_pos]
      nlinarith
    exact ⟨by linarith [hu.1], by linarith [hv.2]⟩
  have hz_lt : ∀ k : ℕ, z k < z (k + 1) := fun k ↦ by
    simp only [z, Nat.cast_add, Nat.cast_one]
    have hpos : 0 < (v - u) / ((m : ℝ) + 1) := div_pos (sub_pos.mpr huv) hm1_pos
    linarith
  have hz_diff : ∀ k : ℕ, z (k + 1) - z k < c := fun k ↦ by
    have heq : z (k + 1) - z k = (v - u) / ((m : ℝ) + 1) := by
      simp only [z, Nat.cast_add, Nat.cast_one]; ring
    rw [heq, div_lt_iff₀ hm1_pos]
    have h1 : v - u < (m : ℝ) * c := (div_lt_iff₀ hc_pos).mp hm
    linarith
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 → g u < g (z k) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have h0 : z 0 = u := by simp [z]
        rw [← h0]
        exact hstep (z 0) (hz_mem 0 (by omega)) (z 1) (hz_mem 1 hk2) (hz_lt 0) (hz_diff 0)
      · have hprev := ih (by omega) (by omega)
        have hnxt := hstep (z k) (hz_mem k (by omega)) (z (k + 1)) (hz_mem (k + 1) hk2)
          (hz_lt k) (hz_diff k)
        exact hprev.trans hnxt
  have hlast : z (m + 1) = v := by
    simp only [z, Nat.cast_add, Nat.cast_one]
    field_simp [hm1_pos.ne']
    ring
  rw [← hlast]
  exact hind (m + 1) (by omega) le_rfl

/-- Clamp a real number into the unit interval `[0, 1]`. -/
private def clampI (u : ℝ) : unitInterval :=
  ⟨max 0 (min u 1), le_max_left 0 _, max_le zero_le_one (min_le_right u 1)⟩

private lemma continuous_clampI : Continuous clampI :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

private lemma clampI_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : (clampI u : ℝ) = u := by
  simp only [clampI, min_eq_left h1, max_eq_right h0]

/-- In a simply connected metric space `E`, every continuous loop `γ : [0, 1] → E` extends to a
continuous disk map `D : [0, 1]² → E` traversing `γ` counterclockwise around `∂([0, 1]²)` at
constant speed `1/4` per side. -/
theorem exists_disk_filling_of_loop {E : Type*} [MetricSpace E] [SimplyConnectedSpace E]
    (γ : ℝ → E) (hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1)) (hγ_closed : γ 0 = γ 1) :
    ∃ D : ℝ × ℝ → E,
      ContinuousOn D (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, D (x, 0) = γ (x / 4)) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, D (1, y) = γ ((1 + y) / 4)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, D (x, 1) = γ ((3 - x) / 4)) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, D (0, y) = γ ((4 - y) / 4)) := by
  let loop : Path (γ 0) (γ 0) :=
    { toFun := fun t ↦ γ t.1
      continuous_toFun :=
        (continuousOn_iff_continuous_domRestrict.mp hγ_cont).comp continuous_id
      source' := rfl
      target' := hγ_closed.symm }
  have hnull : Path.Homotopic loop (Path.refl (γ 0)) :=
    (simply_connected_iff_loops_nullhomotopic.mp ‹SimplyConnectedSpace E›).2 (γ 0) loop
  obtain ⟨H⟩ := hnull
  let cx (p : ℝ × ℝ) : ℝ := 2 * p.1 - 1
  let cy (p : ℝ × ℝ) : ℝ := 2 * p.2 - 1
  let rad (p : ℝ × ℝ) : ℝ := max |cx p| |cy p|
  let s (p : ℝ × ℝ) : unitInterval := clampI (1 - rad p)
  have hcx_cont : Continuous cx := (continuous_const.mul continuous_fst).sub continuous_const
  have hcy_cont : Continuous cy := (continuous_const.mul continuous_snd).sub continuous_const
  have hrad_cont : Continuous rad := hcx_cont.abs.max hcy_cont.abs
  have hs_cont : Continuous s := continuous_clampI.comp (continuous_const.sub hrad_cont)
  let θ0 (p : ℝ × ℝ) : ℝ := (cx p / rad p + 1) / 8
  let θ1 (p : ℝ × ℝ) : ℝ := (cy p / rad p + 3) / 8
  let θ2 (p : ℝ × ℝ) : ℝ := (5 - cx p / rad p) / 8
  let θ3 (p : ℝ × ℝ) : ℝ := (7 - cy p / rad p) / 8
  let F (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : E :=
    if rad p = 0 then γ 0 else H (s p, clampI (θ p))
  have hF_cont : ∀ θ : ℝ × ℝ → ℝ, (∀ p, rad p ≠ 0 → ContinuousAt θ p) → Continuous (F θ) := by
    intro θ hθ
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hr : rad p = 0
    · have hp_val : F θ p = γ 0 := by simp only [F, hr, ite_true]
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hH_open : IsOpen (H ⁻¹' Metric.ball (γ 0) ε) :=
        Metric.isOpen_ball.preimage H.continuous
      have hsub : ({(1 : unitInterval)} ×ˢ (Set.univ : Set unitInterval)) ⊆
          H ⁻¹' Metric.ball (γ 0) ε := by
        rintro ⟨s', t'⟩ ⟨hs', -⟩
        rw [Set.mem_singleton_iff] at hs'
        subst hs'
        change H (1, t') ∈ Metric.ball (γ 0) ε
        have h1 : H (1, t') = γ 0 := H.apply_one t'
        rw [h1]
        exact Metric.mem_ball_self hε
      obtain ⟨U, V, hU_open, -, h1U, hV, hUV⟩ := generalized_tube_lemma
        isCompact_singleton isCompact_univ hH_open hsub
      have hsp1 : s p = 1 := by
        apply Subtype.ext
        simp only [s, hr, sub_zero, Set.Icc.coe_one]
        exact clampI_of_mem zero_le_one le_rfl
      have hpre : s ⁻¹' U ∈ nhds p := hU_open.preimage hs_cont |>.mem_nhds (by
        rw [Set.mem_preimage, hsp1]; exact h1U rfl)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
      refine ⟨δ, hδ, fun q hq ↦ ?_⟩
      rw [hp_val]
      by_cases hrq : rad q = 0
      · simp only [F, hrq, ite_true, dist_self]; exact hε
      · simp only [F, hrq, ite_false]
        exact hUV ⟨hball hq, hV (Set.mem_univ _)⟩
    · have hopen : IsOpen {q : ℝ × ℝ | rad q ≠ 0} := isOpen_ne.preimage hrad_cont
      have hnhds : {q : ℝ × ℝ | rad q ≠ 0} ∈ nhds p := hopen.mem_nhds hr
      have hcont_g : ContinuousAt (fun q ↦ H (s q, clampI (θ q))) p :=
        H.continuous.continuousAt.comp
          (hs_cont.continuousAt.prodMk (continuous_clampI.continuousAt.comp (hθ p hr)))
      exact hcont_g.congr (Filter.eventually_of_mem hnhds (fun q hq ↦ by
        have hq' : rad q ≠ 0 := hq
        simp only [F, hq', ite_false]))
  have hF0_cont : Continuous (F θ0) := hF_cont θ0 (fun p hr ↦
    (((hcx_cont.continuousAt.div hrad_cont.continuousAt hr).add continuousAt_const).div_const 8))
  have hF1_cont : Continuous (F θ1) := hF_cont θ1 (fun p hr ↦
    (((hcy_cont.continuousAt.div hrad_cont.continuousAt hr).add continuousAt_const).div_const 8))
  have hF2_cont : Continuous (F θ2) := hF_cont θ2 (fun p hr ↦
    ((continuousAt_const.sub (hcx_cont.continuousAt.div hrad_cont.continuousAt hr)).div_const 8))
  have hF3_cont : Continuous (F θ3) := hF_cont θ3 (fun p hr ↦
    ((continuousAt_const.sub (hcy_cont.continuousAt.div hrad_cont.continuousAt hr)).div_const 8))
  let S0 : Set (ℝ × ℝ) := {p | cy p ≤ -|cx p|}
  let S1 : Set (ℝ × ℝ) := {p | |cy p| ≤ cx p}
  let S2 : Set (ℝ × ℝ) := {p | |cx p| ≤ cy p}
  let S3 : Set (ℝ × ℝ) := {p | cx p ≤ -|cy p|}
  have hS0_cl : IsClosed S0 := isClosed_le hcy_cont hcx_cont.abs.neg
  have hS1_cl : IsClosed S1 := isClosed_le hcy_cont.abs hcx_cont
  have hS2_cl : IsClosed S2 := isClosed_le hcx_cont.abs hcy_cont
  have hS3_cl : IsClosed S3 := isClosed_le hcx_cont hcy_cont.abs.neg
  classical
  let D (p : ℝ × ℝ) : E :=
    if p ∈ S0 then F θ0 p
    else if p ∈ S1 then F θ1 p
    else if p ∈ S2 then F θ2 p
    else F θ3 p
  have hH_end : ∀ u : unitInterval, H (u, 0) = γ 0 ∧ H (u, 1) = γ 0 := fun u ↦
    ⟨H.prop' u 0 (Or.inl rfl), (H.prop' u 1 (Or.inr rfl)).trans hγ_closed.symm⟩
  have h01 : ∀ p ∈ S0 ∩ S1, F θ0 p = F θ1 p := by
    rintro p ⟨h0, h1⟩
    change cy p ≤ -|cx p| at h0
    change |cy p| ≤ cx p at h1
    by_cases hr : rad p = 0
    · simp only [F, hr, ite_true]
    · simp only [F, hr, ite_false]
      have hcx_nn : 0 ≤ cx p := (abs_nonneg (cy p)).trans h1
      have hcy_eq : cy p = -cx p := by
        have hle1 : cy p ≤ -cx p := by rwa [abs_of_nonneg hcx_nn] at h0
        have hle2 : -cx p ≤ cy p := (abs_le.mp h1).1
        linarith
      have hrad_eq : rad p = cx p := by
        simp only [rad, hcy_eq, abs_neg, max_self, abs_of_nonneg hcx_nn]
      have hcx_ne : cx p ≠ 0 := by rwa [← hrad_eq]
      have hθ : θ0 p = θ1 p := by
        simp only [θ0, θ1, hrad_eq, hcy_eq, div_self hcx_ne, neg_div]
        ring
      rw [hθ]
  have h12 : ∀ p ∈ S1 ∩ S2, F θ1 p = F θ2 p := by
    rintro p ⟨h1, h2⟩
    change |cy p| ≤ cx p at h1
    change |cx p| ≤ cy p at h2
    by_cases hr : rad p = 0
    · simp only [F, hr, ite_true]
    · simp only [F, hr, ite_false]
      have hcx_nn : 0 ≤ cx p := (abs_nonneg (cy p)).trans h1
      have hcy_nn : 0 ≤ cy p := (abs_nonneg (cx p)).trans h2
      have heq : cx p = cy p := by
        have h1' : cy p ≤ cx p := by rwa [abs_of_nonneg hcy_nn] at h1
        have h2' : cx p ≤ cy p := by rwa [abs_of_nonneg hcx_nn] at h2
        linarith
      have hrad_eq : rad p = cx p := by
        simp only [rad, heq, max_self, abs_of_nonneg hcy_nn]
      have hcx_ne : cx p ≠ 0 := by rwa [← hrad_eq]
      have hθ : θ1 p = θ2 p := by
        simp only [θ1, θ2, hrad_eq, ← heq, div_self hcx_ne]
        ring
      rw [hθ]
  have h23 : ∀ p ∈ S2 ∩ S3, F θ2 p = F θ3 p := by
    rintro p ⟨h2, h3⟩
    change |cx p| ≤ cy p at h2
    change cx p ≤ -|cy p| at h3
    by_cases hr : rad p = 0
    · simp only [F, hr, ite_true]
    · simp only [F, hr, ite_false]
      have hcy_nn : 0 ≤ cy p := (abs_nonneg (cx p)).trans h2
      have hcx_eq : cx p = -cy p := by
        have h1' : cx p ≤ -cy p := by rwa [abs_of_nonneg hcy_nn] at h3
        have h2' : -cy p ≤ cx p := (abs_le.mp h2).1
        linarith
      have hrad_eq : rad p = cy p := by
        simp only [rad, hcx_eq, abs_neg, max_self, abs_of_nonneg hcy_nn]
      have hcy_ne : cy p ≠ 0 := by rwa [← hrad_eq]
      have hθ : θ2 p = θ3 p := by
        simp only [θ2, θ3, hrad_eq, hcx_eq, div_self hcy_ne, neg_div]
        ring
      rw [hθ]
  have h30 : ∀ p ∈ S3 ∩ S0, F θ3 p = F θ0 p := by
    rintro p ⟨h3, h0⟩
    change cx p ≤ -|cy p| at h3
    change cy p ≤ -|cx p| at h0
    by_cases hr : rad p = 0
    · simp only [F, hr, ite_true]
    · simp only [F, hr, ite_false]
      have hcx_np : cx p ≤ 0 := h3.trans (neg_nonpos.mpr (abs_nonneg _))
      have hcy_np : cy p ≤ 0 := h0.trans (neg_nonpos.mpr (abs_nonneg _))
      have heq : cx p = cy p := by
        have h1' : cx p ≤ cy p := by
          have := h3; rwa [abs_of_nonpos hcy_np, neg_neg] at this
        have h2' : cy p ≤ cx p := by
          have := h0; rwa [abs_of_nonpos hcx_np, neg_neg] at this
        linarith
      have hrad_eq : rad p = -cx p := by
        simp only [rad, heq, max_self, abs_of_nonpos hcy_np]
      have hcx_ne : cx p ≠ 0 := by
        intro h; apply hr; rw [hrad_eq, h, neg_zero]
      have hθ0 : θ0 p = 0 := by
        simp only [θ0, hrad_eq, div_neg, div_self hcx_ne]; ring
      have hθ3 : θ3 p = 1 := by
        simp only [θ3, hrad_eq, ← heq, div_neg, div_self hcx_ne]; ring
      have hc0 : clampI (θ0 p) = 0 := by
        apply Subtype.ext; rw [hθ0, clampI_of_mem le_rfl zero_le_one]; rfl
      have hc3 : clampI (θ3 p) = 1 := by
        apply Subtype.ext; rw [hθ3, clampI_of_mem zero_le_one le_rfl]; rfl
      rw [hc3, hc0, (hH_end (s p)).2, (hH_end (s p)).1]
  have hD_S0 : ∀ p ∈ S0, D p = F θ0 p := fun p hp ↦ by simp only [D, hp, ite_true]
  have hD_S1 : ∀ p ∈ S1, D p = F θ1 p := fun p hp ↦ by
    by_cases h0 : p ∈ S0
    · simp only [D, h0, ite_true]; exact h01 p ⟨h0, hp⟩
    · simp only [D, h0, hp, ite_false, ite_true]
  have hD_S2 : ∀ p ∈ S2, D p = F θ2 p := fun p hp ↦ by
    by_cases h0 : p ∈ S0
    · have hr : rad p = 0 := by
        have hp' : |cx p| ≤ cy p := hp
        have h0' : cy p ≤ -|cx p| := h0
        have hcx0 : cx p = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (cx p)])
        have hcy0 : cy p = 0 := by
          have h1 : 0 ≤ cy p := by rwa [hcx0, abs_zero] at hp'
          have h2 : cy p ≤ 0 := by rwa [hcx0, abs_zero, neg_zero] at h0'
          linarith
        simp only [rad, hcx0, hcy0, abs_zero, max_self]
      simp only [D, h0, ite_true, F, hr]
    · by_cases h1 : p ∈ S1
      · simp only [D, h0, h1, ite_false, ite_true]; exact h12 p ⟨h1, hp⟩
      · simp only [D, h0, h1, hp, ite_false, ite_true]
  have hD_S3 : ∀ p ∈ S3, D p = F θ3 p := fun p hp ↦ by
    by_cases h0 : p ∈ S0
    · simp only [D, h0, ite_true]; exact (h30 p ⟨hp, h0⟩).symm
    · by_cases h1 : p ∈ S1
      · have hr : rad p = 0 := by
          have h1' : |cy p| ≤ cx p := h1
          have hp' : cx p ≤ -|cy p| := hp
          have hcy0 : cy p = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (cy p)])
          have hcx0 : cx p = 0 := by
            have h1'' : 0 ≤ cx p := by rwa [hcy0, abs_zero] at h1'
            have h2'' : cx p ≤ 0 := by rwa [hcy0, abs_zero, neg_zero] at hp'
            linarith
          simp only [rad, hcx0, hcy0, abs_zero, max_self]
        simp only [D, h0, h1, ite_false, ite_true, F, hr]
      · by_cases h2 : p ∈ S2
        · simp only [D, h0, h1, h2, ite_false, ite_true]; exact h23 p ⟨h2, hp⟩
        · simp only [D, h0, h1, h2, ite_false]
  have hcov : S0 ∪ S1 ∪ S2 ∪ S3 = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_univ, iff_true, S0, S1, S2, S3, Set.mem_ofPred_eq]
    rcases le_total |cx p| |cy p| with h | h
    · rcases le_total 0 (cy p) with hcy | hcy
      · left; right; rwa [abs_of_nonneg hcy] at h
      · left; left; left; rw [abs_of_nonpos hcy] at h; linarith
    · rcases le_total 0 (cx p) with hcx | hcx
      · left; left; right; rwa [abs_of_nonneg hcx] at h
      · right; rw [abs_of_nonpos hcx] at h; linarith
  have hD_cont_univ : ContinuousOn D Set.univ := by
    rw [← hcov]
    have h0 : ContinuousOn D S0 := hF0_cont.continuousOn.congr hD_S0
    have h1 : ContinuousOn D S1 := hF1_cont.continuousOn.congr hD_S1
    have h2 : ContinuousOn D S2 := hF2_cont.continuousOn.congr hD_S2
    have h3 : ContinuousOn D S3 := hF3_cont.continuousOn.congr hD_S3
    exact (((h0.union_of_isClosed h1 hS0_cl hS1_cl).union_of_isClosed h2
      (hS0_cl.union hS1_cl) hS2_cl).union_of_isClosed h3
      ((hS0_cl.union hS1_cl).union hS2_cl) hS3_cl)
  have hH0 : ∀ t : unitInterval, H (0, t) = γ t.1 := fun t ↦ H.apply_zero t
  refine ⟨D, hD_cont_univ.mono (Set.subset_univ _), ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hcx_le : |cx (x, 0)| ≤ 1 := abs_le.mpr ⟨by simp [cx]; linarith [hx.1],
      by simp [cx]; linarith [hx.2]⟩
    have hcy_eq : cy (x, 0) = -1 := by simp [cy]
    have hmem : (x, (0 : ℝ)) ∈ S0 := by
      change cy (x, 0) ≤ -|cx (x, 0)|; rw [hcy_eq]; linarith
    have hrad1 : rad (x, 0) = 1 := by
      simp only [rad, hcy_eq, abs_neg, abs_one, max_eq_right hcx_le]
    have hs0 : s (x, 0) = 0 := by
      apply Subtype.ext; simp only [s, hrad1, sub_self, Set.Icc.coe_zero]
      exact clampI_of_mem le_rfl zero_le_one
    have hθ : θ0 (x, 0) = x / 4 := by simp only [θ0, cx, hrad1, div_one]; ring
    rw [hD_S0 _ hmem]; simp only [F, hrad1, one_ne_zero, ite_false, hs0, hθ, hH0]
    rw [clampI_of_mem (by linarith [hx.1]) (by linarith [hx.2])]
  · intro y hy
    have hcy_le : |cy (1, y)| ≤ 1 := abs_le.mpr ⟨by simp [cy]; linarith [hy.1],
      by simp [cy]; linarith [hy.2]⟩
    have hcx_eq : cx (1, y) = 1 := by simp [cx]; ring
    have hmem : ((1 : ℝ), y) ∈ S1 := by
      change |cy (1, y)| ≤ cx (1, y); rw [hcx_eq]; exact hcy_le
    have hrad1 : rad (1, y) = 1 := by
      simp only [rad, hcx_eq, abs_one, max_eq_left hcy_le]
    have hs0 : s (1, y) = 0 := by
      apply Subtype.ext; simp only [s, hrad1, sub_self, Set.Icc.coe_zero]
      exact clampI_of_mem le_rfl zero_le_one
    have hθ : θ1 (1, y) = (1 + y) / 4 := by simp only [θ1, cy, hrad1, div_one]; ring
    rw [hD_S1 _ hmem]; simp only [F, hrad1, one_ne_zero, ite_false, hs0, hθ, hH0]
    rw [clampI_of_mem (by linarith [hy.1]) (by linarith [hy.2])]
  · intro x hx
    have hcx_le : |cx (x, 1)| ≤ 1 := abs_le.mpr ⟨by simp [cx]; linarith [hx.1],
      by simp [cx]; linarith [hx.2]⟩
    have hcy_eq : cy (x, 1) = 1 := by simp [cy]; ring
    have hmem : (x, (1 : ℝ)) ∈ S2 := by
      change |cx (x, 1)| ≤ cy (x, 1); rw [hcy_eq]; exact hcx_le
    have hrad1 : rad (x, 1) = 1 := by
      simp only [rad, hcy_eq, abs_one, max_eq_right hcx_le]
    have hs0 : s (x, 1) = 0 := by
      apply Subtype.ext; simp only [s, hrad1, sub_self, Set.Icc.coe_zero]
      exact clampI_of_mem le_rfl zero_le_one
    have hθ : θ2 (x, 1) = (3 - x) / 4 := by simp only [θ2, cx, hrad1, div_one]; ring
    rw [hD_S2 _ hmem]; simp only [F, hrad1, one_ne_zero, ite_false, hs0, hθ, hH0]
    rw [clampI_of_mem (by linarith [hx.2]) (by linarith [hx.1])]
  · intro y hy
    have hcy_le : |cy (0, y)| ≤ 1 := abs_le.mpr ⟨by simp [cy]; linarith [hy.1],
      by simp [cy]; linarith [hy.2]⟩
    have hcx_eq : cx (0, y) = -1 := by simp [cx]
    have hmem : ((0 : ℝ), y) ∈ S3 := by
      change cx (0, y) ≤ -|cy (0, y)|; rw [hcx_eq]; linarith
    have hrad1 : rad (0, y) = 1 := by
      simp only [rad, hcx_eq, abs_neg, abs_one, max_eq_left hcy_le]
    have hs0 : s (0, y) = 0 := by
      apply Subtype.ext; simp only [s, hrad1, sub_self, Set.Icc.coe_zero]
      exact clampI_of_mem le_rfl zero_le_one
    have hθ : θ3 (0, y) = (4 - y) / 4 := by simp only [θ3, cy, hrad1, div_one]; ring
    rw [hD_S3 _ hmem]; simp only [F, hrad1, one_ne_zero, ite_false, hs0, hθ, hH0]
    rw [clampI_of_mem (by linarith [hy.2]) (by linarith [hy.1])]

end DiskFilling

/-! ### 2. Convex chart boxes and monotone straight chart segments -/

section ConvexChartBox

private lemma norm_realEquivEuclideanOne (t : ℝ) : ‖realEquivEuclideanOne t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, realEquivEuclideanOne_apply, Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_sq_eq_abs t

/-- Straight-line segment between `p₀` and `p₁` inside a `(1, u)` local product chart `h`. -/
noncomputable def segChart {E : Type*} [TopologicalSpace E] {u : ℕ}
    (h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : IsOpenEmbedding h) (p₀ p₁ : E) (τ : ℝ) : E :=
  h (realEquivEuclideanOne ((1 - τ) * chartCoordS h hh p₀ + τ * chartCoordS h hh p₁),
     (1 - τ) • chartCoordU h hh p₀ + τ • chartCoordU h hh p₁)

@[simp] lemma chartCoordS_segChart {E : Type*} [TopologicalSpace E] {u : ℕ}
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : IsOpenEmbedding h) (p₀ p₁ : E) (τ : ℝ) :
    chartCoordS h hh (segChart h hh p₀ p₁ τ) =
      (1 - τ) * chartCoordS h hh p₀ + τ * chartCoordS h hh p₁ := by
  simp only [segChart, chartCoordS_apply, realEquivEuclideanOne_apply]

lemma segChart_zero {E : Type*} [TopologicalSpace E] {u : ℕ}
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : IsOpenEmbedding h) {p₀ p₁ : E} (hp₀ : p₀ ∈ Set.range h) :
    segChart h hh p₀ p₁ 0 = p₀ := by
  simp only [segChart, sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul]
  exact chart_apply_coords hh hp₀

lemma segChart_one {E : Type*} [TopologicalSpace E] {u : ℕ}
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : IsOpenEmbedding h) {p₀ p₁ : E} (hp₁ : p₁ ∈ Set.range h) :
    segChart h hh p₀ p₁ 1 = p₁ := by
  simp only [segChart, sub_self, zero_mul, one_mul, zero_add, zero_smul, one_smul]
  exact chart_apply_coords hh hp₁

lemma segChart_rev {E : Type*} [TopologicalSpace E] {u : ℕ}
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : IsOpenEmbedding h) (p₀ p₁ : E) (τ : ℝ) :
    segChart h hh p₁ p₀ (1 - τ) = segChart h hh p₀ p₁ τ := by
  simp only [segChart]
  congr 1
  refine Prod.ext (congrArg realEquivEuclideanOne (by ring)) ?_
  dsimp only
  rw [sub_sub_cancel, add_comm]

lemma continuous_segChart {E : Type*} [TopologicalSpace E] {u : ℕ}
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : IsOpenEmbedding h) (p₀ p₁ : E) :
    Continuous (segChart h hh p₀ p₁) :=
  hh.continuous.comp
    ((realEquivEuclideanOne.continuous.comp
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))).prodMk
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)))

lemma segChart_mem_box {E : Type*} [TopologicalSpace E] {u : ℕ}
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : IsOpenEmbedding h) {η : ℝ} {p₀ p₁ : E}
    (hp₀ : p₀ ∈ h '' (Metric.ball 0 η ×ˢ Metric.ball 0 η))
    (hp₁ : p₁ ∈ h '' (Metric.ball 0 η ×ˢ Metric.ball 0 η))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    segChart h hh p₀ p₁ τ ∈ h '' (Metric.ball 0 η ×ˢ Metric.ball 0 η) := by
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, rfl⟩ := hp₀
  obtain ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁⟩, rfl⟩ := hp₁
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_realEquivEuclideanOne]
    rw [Metric.mem_ball, dist_zero_right] at ha₀ ha₁
    have hs0 : |chartCoordS h hh (h (a₀, b₀))| < η := by
      rw [chartCoordS_apply]
      have heq : realEquivEuclideanOne (a₀ 0) = a₀ := by
        ext i; rw [Subsingleton.elim i 0]; rfl
      rwa [← norm_realEquivEuclideanOne, heq]
    have hs1 : |chartCoordS h hh (h (a₁, b₁))| < η := by
      rw [chartCoordS_apply]
      have heq : realEquivEuclideanOne (a₁ 0) = a₁ := by
        ext i; rw [Subsingleton.elim i 0]; rfl
      rwa [← norm_realEquivEuclideanOne, heq]
    calc |(1 - τ) * chartCoordS h hh (h (a₀, b₀)) + τ * chartCoordS h hh (h (a₁, b₁))|
        ≤ |(1 - τ) * chartCoordS h hh (h (a₀, b₀))| +
          |τ * chartCoordS h hh (h (a₁, b₁))| := abs_add_le _ _
      _ = (1 - τ) * |chartCoordS h hh (h (a₀, b₀))| +
          τ * |chartCoordS h hh (h (a₁, b₁))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ.2), abs_of_nonneg hτ.1]
      _ < (1 - τ) * η + τ * η := by
            by_cases h0 : τ = 0
            · subst h0; linarith
            · have hτp : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm h0)
              nlinarith [hτ.2]
      _ = η := by ring
  · rw [Metric.mem_ball, dist_zero_right] at hb₀ hb₁ ⊢
    rw [chartCoordU_apply, chartCoordU_apply]
    calc ‖(1 - τ) • b₀ + τ • b₁‖
        ≤ ‖(1 - τ) • b₀‖ + ‖τ • b₁‖ := norm_add_le _ _
      _ = (1 - τ) * ‖b₀‖ + τ * ‖b₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ.2),
              Real.norm_of_nonneg hτ.1]
      _ < (1 - τ) * η + τ * η := by
            by_cases h0 : τ = 0
            · subst h0; linarith
            · have hτp : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm h0)
              nlinarith [hτ.2]
      _ = η := by ring

/-- Order compatibility of `chartCoordS` across any convex chart box `U` contained in
`range (hpos c)`. -/
lemma chartCoordS_lt_iff_of_convexBox {E : Type*} [MetricSpace E] {u : ℕ}
    {f : E ≃ₜ E} {ε : ℝ}
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u f ε (hpos a))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u f ε (hpos a))
      (hb : IsLocalProductChart 1 u f ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂, hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    {z₀ c : E} {η : ℝ}
    (hU_sub : hpos z₀ '' (Metric.ball 0 η ×ˢ Metric.ball 0 η) ⊆ Set.range (hpos c))
    {p₀ p₁ : E}
    (hp₀ : p₀ ∈ hpos z₀ '' (Metric.ball 0 η ×ˢ Metric.ball 0 η))
    (hp₁ : p₁ ∈ hpos z₀ '' (Metric.ball 0 η ×ˢ Metric.ball 0 η)) :
    chartCoordS (hpos z₀) (hh z₀).1 p₀ < chartCoordS (hpos z₀) (hh z₀).1 p₁ ↔
      chartCoordS (hpos c) (hh c).1 p₀ < chartCoordS (hpos c) (hh c).1 p₁ := by
  have hfwd : ∀ {x y : E},
      x ∈ hpos z₀ '' (Metric.ball 0 η ×ˢ Metric.ball 0 η) →
      y ∈ hpos z₀ '' (Metric.ball 0 η ×ˢ Metric.ball 0 η) →
      chartCoordS (hpos z₀) (hh z₀).1 x < chartCoordS (hpos z₀) (hh z₀).1 y →
      chartCoordS (hpos c) (hh c).1 x < chartCoordS (hpos c) (hh c).1 y := by
    intro x y hx hy hlt
    obtain ⟨⟨ax, bx⟩, ⟨hax, hbx⟩, rfl⟩ := hx
    obtain ⟨⟨ay, by_⟩, ⟨hay, hby⟩, rfl⟩ := hy
    rw [Metric.mem_ball, dist_zero_right] at hax hay
    have hax_eq : realEquivEuclideanOne (ax 0) = ax := by
      ext i; rw [Subsingleton.elim i 0]; rfl
    have hay_eq : realEquivEuclideanOne (ay 0) = ay := by
      ext i; rw [Subsingleton.elim i 0]; rfl
    have hax_abs : |ax 0| < η := by rwa [← norm_realEquivEuclideanOne, hax_eq]
    have hay_abs : |ay 0| < η := by rwa [← norm_realEquivEuclideanOne, hay_eq]
    rw [chartCoordS_apply, chartCoordS_apply] at hlt
    have hseg : ∀ t ∈ Set.Icc (ax 0) (ay 0),
        hpos z₀ (realEquivEuclideanOne t, bx) ∈ Set.range (hpos c) := fun t ht ↦ by
      apply hU_sub
      refine ⟨(realEquivEuclideanOne t, bx), ⟨?_, hbx⟩, rfl⟩
      rw [Metric.mem_ball, dist_zero_right, norm_realEquivEuclideanOne]
      rw [abs_lt] at hax_abs hay_abs ⊢
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlt_c := hinc z₀ c (hh z₀) (hh c) bx hlt hseg
    rw [hax_eq, hay_eq] at hlt_c
    have hq_in : hpos z₀ (ay, bx) ∈ Set.range (hpos c) := by
      rw [← hay_eq]; exact hseg (ay 0) ⟨hlt.le, le_rfl⟩
    have hy_in : hpos z₀ (ay, by_) ∈ Set.range (hpos c) :=
      hU_sub ⟨(ay, by_), ⟨by rwa [Metric.mem_ball, dist_zero_right], hby⟩, rfl⟩
    have hq_eq : chartCoordS (hpos c) (hh c).1 (hpos z₀ (ay, bx)) =
        chartCoordS (hpos c) (hh c).1 (hpos z₀ (ay, by_)) :=
      (chartCoordS_eq_iff_of_overlap (hh z₀) (hh c) ⟨_, rfl⟩ ⟨_, rfl⟩ hq_in hy_in).mp (by
        simp only [chartCoordS_apply])
    rwa [hq_eq] at hlt_c
  constructor
  · exact hfwd hp₀ hp₁
  · intro hlt
    rcases lt_trichotomy (chartCoordS (hpos z₀) (hh z₀).1 p₀)
        (chartCoordS (hpos z₀) (hh z₀).1 p₁) with h | h | h
    · exact h
    · have heq := (chartCoordS_eq_iff_of_overlap (hh z₀) (hh c)
        (Set.image_subset_range _ _ hp₀) (Set.image_subset_range _ _ hp₁)
        (hU_sub hp₀) (hU_sub hp₁)).mp h
      exact (hlt.ne heq).elim
    · exact (lt_asymm hlt (hfwd hp₁ hp₀ h)).elim

lemma segChart_strictMono_or_strictAnti {E : Type*} [MetricSpace E] {u : ℕ}
    {f : E ≃ₜ E} {ε : ℝ}
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u f ε (hpos a))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u f ε (hpos a))
      (hb : IsLocalProductChart 1 u f ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂, hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    {z₀ c : E} {η : ℝ}
    (hU_sub : hpos z₀ '' (Metric.ball 0 η ×ˢ Metric.ball 0 η) ⊆ Set.range (hpos c))
    {p₀ p₁ : E}
    (hp₀ : p₀ ∈ hpos z₀ '' (Metric.ball 0 η ×ˢ Metric.ball 0 η))
    (hp₁ : p₁ ∈ hpos z₀ '' (Metric.ball 0 η ×ˢ Metric.ball 0 η))
    (hne : chartCoordS (hpos c) (hh c).1 p₀ ≠ chartCoordS (hpos c) (hh c).1 p₁) :
    StrictMonoOn (fun τ ↦ chartCoordS (hpos c) (hh c).1
      (segChart (hpos z₀) (hh z₀).1 p₀ p₁ τ)) (Set.Icc (0 : ℝ) 1) ∨
    StrictAntiOn (fun τ ↦ chartCoordS (hpos c) (hh c).1
      (segChart (hpos z₀) (hh z₀).1 p₀ p₁ τ)) (Set.Icc (0 : ℝ) 1) := by
  have hne0 : chartCoordS (hpos z₀) (hh z₀).1 p₀ ≠ chartCoordS (hpos z₀) (hh z₀).1 p₁ := by
    intro heq
    exact hne ((chartCoordS_eq_iff_of_overlap (hh z₀) (hh c)
      (Set.image_subset_range _ _ hp₀) (Set.image_subset_range _ _ hp₁)
      (hU_sub hp₀) (hU_sub hp₁)).mp heq)
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · left
    intro τ₁ hτ₁ τ₂ hτ₂ hτ
    rw [← chartCoordS_lt_iff_of_convexBox hpos hh hinc hU_sub
      (segChart_mem_box (hh z₀).1 hp₀ hp₁ hτ₁) (segChart_mem_box (hh z₀).1 hp₀ hp₁ hτ₂)]
    simp only [segChart, chartCoordS_apply, realEquivEuclideanOne_apply]
    nlinarith
  · right
    intro τ₁ hτ₁ τ₂ hτ₂ hτ
    rw [← chartCoordS_lt_iff_of_convexBox hpos hh hinc hU_sub
      (segChart_mem_box (hh z₀).1 hp₀ hp₁ hτ₂) (segChart_mem_box (hh z₀).1 hp₀ hp₁ hτ₁)]
    simp only [segChart, chartCoordS_apply, realEquivEuclideanOne_apply]
    nlinarith

/-- Every point `z : E` has an open convex chart box `U ⊆ Metric.ball z (r₀ / 4)` containing
`Metric.ball z (2 * ρ)` for some `0 < ρ < r₀ / 8`. -/
lemma exists_convexBox_ball {E : Type*} [MetricSpace E] {u : ℕ}
    {f : E ≃ₜ E} {ε r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u f ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (z : E) :
    ∃ η > 0, ∃ ρ > 0, ρ < r₀ / 8 ∧
      Metric.ball z (2 * ρ) ⊆ hpos z '' (Metric.ball 0 η ×ˢ Metric.ball 0 η) ∧
      hpos z '' (Metric.ball 0 η ×ˢ Metric.ball 0 η) ⊆ Metric.ball z (r₀ / 4) := by
  have hpre_open : IsOpen (hpos z ⁻¹' Metric.ball z (r₀ / 4)) :=
    Metric.isOpen_ball.preimage (hh z).1.1.continuous
  have h0_mem : ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin u))) ∈
      hpos z ⁻¹' Metric.ball z (r₀ / 4) := by
    rw [Set.mem_preimage, (hh z).2.1]
    exact Metric.mem_ball_self (by linarith)
  obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp hpre_open _ h0_mem
  have hbox_sub : hpos z '' (Metric.ball 0 η ×ˢ Metric.ball 0 η) ⊆ Metric.ball z (r₀ / 4) := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    apply hη_sub
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ha hb
  have hbox_open : IsOpen (hpos z '' (Metric.ball 0 η ×ˢ Metric.ball 0 η)) :=
    (hh z).1.1.isOpenMap _ (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hz_in : z ∈ hpos z '' (Metric.ball 0 η ×ˢ Metric.ball 0 η) :=
    ⟨(0, 0), ⟨Metric.mem_ball_self hη, Metric.mem_ball_self hη⟩, (hh z).2.1⟩
  obtain ⟨ρ', hρ', hρ'_sub⟩ := Metric.isOpen_iff.mp hbox_open z hz_in
  let ρ : ℝ := min (ρ' / 2) (r₀ / 16)
  refine ⟨η, hη, ρ, by positivity, lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_, hbox_sub⟩
  exact (Metric.ball_subset_ball (by
    have h1 : ρ ≤ ρ' / 2 := min_le_left _ _; linarith)).trans hρ'_sub

end ConvexChartBox


end Dynamics
