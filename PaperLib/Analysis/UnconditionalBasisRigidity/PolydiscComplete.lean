module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscCauchy

/-!
# Completeness of the Polydisc Analytic Hardy Space `PolydiscHardy p d`

Proves that `PolydiscHardy p d` (`0 < p ≤ 2`) is complete (`CompleteSpace (PolydiscHardy p d)`)
via countable generation of its quasi-norm uniformity, uniform convergence on compact subpolydiscs
(from the interior Poisson bound), and passage to the limit in the multidimensional Cauchy integral
formula.
-/

open scoped Topology Uniformity
open MeasureTheory Set Filter Finset

noncomputable section

public section

namespace PolydiscHardy

/-! ### Section 3: Completeness of `PolydiscHardy p d` (`0 < p ≤ 2`) -/

/-- The uniformity of `PolydiscHardy p d` is countably generated. -/
theorem isCountablyGenerated_uniformity (p : ℝ) (d : ℕ) [Fact (0 < p)] :
    (𝓤 (PolydiscHardy p d)).IsCountablyGenerated := by
  have hnat : (𝓤 (PolydiscHardy p d)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ {x : PolydiscHardy p d × PolydiscHardy p d |
        ‖x.1 - x.2‖ < ((n + 1 : ℕ) : ℝ)⁻¹}) := by
    refine Filter.hasBasis_iff.mpr fun t ↦ ?_
    rw [(uniformity_hasBasis (p := p) (d := d)).mem_iff]
    constructor
    · rintro ⟨ε, hε, hsub⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨n, trivial, fun x hx ↦ hsub ?_⟩
      change ‖x.1 - x.2‖ < ε
      rw [one_div] at hn
      push_cast at hx
      exact lt_trans hx hn
    · rintro ⟨n, _, hsub⟩
      exact ⟨((n + 1 : ℕ) : ℝ)⁻¹, by positivity, hsub⟩
  exact hnat.isCountablyGenerated

/-- **Completeness of `PolydiscHardy p d`** (`0 < p ≤ 2`). -/
theorem completeSpace_polydiscHardy {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp2 : p ≤ 2) :
    CompleteSpace (PolydiscHardy p d) := by
  have hp : 0 < p := Fact.out
  have hcg : (𝓤 (PolydiscHardy p d)).IsCountablyGenerated := isCountablyGenerated_uniformity p d
  refine @UniformSpace.complete_of_cauchySeq_tendsto _ _ hcg fun u hu ↦ ?_
  have hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ < ε := by
    intro ε hε
    have hmem := (uniformity_hasBasis (p := p) (d := d)).mem_of_mem hε
    obtain ⟨N, hN⟩ := cauchySeq_iff.mp hu _ hmem
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  have hpt_cauchy : ∀ z ∈ unitPolydisc d, ∃ c : ℂ, Tendsto (fun n ↦ u n z) atTop (𝓝 c) := by
    intro z hz
    have hrad : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ ∀ i : Fin d, ‖z i‖ ≤ s := by
      by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ ‖z i‖) hne
        exact ⟨‖z i₀‖, _root_.norm_nonneg _, mem_unitPolydisc_iff.mp hz i₀,
          fun i ↦ hi₀ i (Finset.mem_univ i)⟩
      · refine ⟨0, le_rfl, zero_lt_one, fun i ↦ False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩
    obtain ⟨s, hs0, hs1, hzs⟩ := hrad
    set M : ℝ := (((1 + s) / (1 - s)) ^ d) ^ (1 / p) + 1 with hM_def
    have hM : 0 < M := by positivity
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := hcauchy (ε / M) (div_pos hε hM)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := norm_apply_le_of_le hp2 (u m - u n) hs0 hs1 hzs
    rw [sub_apply] at h1
    have hleM : (((1 + s) / (1 - s)) ^ d) ^ (1 / p) ≤ M := by linarith [hM_def]
    calc ‖u m z - u n z‖ ≤ M * ‖u m - u n‖ :=
          h1.trans (mul_le_mul_of_nonneg_right hleM (norm_nonneg _))
      _ < M * (ε / M) := mul_lt_mul_of_pos_left (hN m hm n hn) hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  classical
  let gFun : (Fin d → ℂ) → ℂ := fun z ↦
    if hz : z ∈ unitPolydisc d then Classical.choose (hpt_cauchy z hz) else 0
  have hg_tend : ∀ z ∈ unitPolydisc d, Tendsto (fun n ↦ u n z) atTop (𝓝 (gFun z)) := fun z hz ↦ by
    simp only [gFun, hz, ↓reduceDIte]
    exact Classical.choose_spec (hpt_cauchy z hz)
  have hg_unif : ∀ {s : ℝ}, 0 ≤ s → s < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ ≤ s) → ‖u n z - gFun z‖ ≤ ε := by
    intro s hs0 hs1 ε hε
    set M : ℝ := (((1 + s) / (1 - s)) ^ d) ^ (1 / p) + 1 with hM_def
    have hM : 0 < M := by positivity
    obtain ⟨N, hN⟩ := hcauchy (ε / M) (div_pos hε hM)
    refine ⟨N, fun n hn z hz ↦ ?_⟩
    have hz_mem : z ∈ unitPolydisc d := mem_unitPolydisc_iff.mpr fun i ↦ (hz i).trans_lt hs1
    have htend : Tendsto (fun m ↦ ‖u n z - u m z‖) atTop (𝓝 ‖u n z - gFun z‖) :=
      ((tendsto_const_nhds.sub (hg_tend z hz_mem)).norm)
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have h1 := norm_apply_le_of_le hp2 (u n - u m) hs0 hs1 hz
    rw [sub_apply] at h1
    have hleM : (((1 + s) / (1 - s)) ^ d) ^ (1 / p) ≤ M := by linarith [hM_def]
    calc ‖u n z - u m z‖ ≤ M * ‖u n - u m‖ :=
          h1.trans (mul_le_mul_of_nonneg_right hleM (norm_nonneg _))
      _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left (hN n hn m hm).le hM.le
      _ = ε := mul_div_cancel₀ ε hM.ne'
  have hg_cont_torus : ∀ {s : ℝ}, 0 < s → s < 1 →
      Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
        gFun (polydiscRadialPoint (fun _ ↦ s) θ) := fun {s} hs0 hs1 ↦ by
    have hunif : TendstoUniformly
        (fun n (θ : Fin d → AddCircle (1 : ℝ)) ↦ u n (polydiscRadialPoint (fun _ ↦ s) θ))
        (fun θ ↦ gFun (polydiscRadialPoint (fun _ ↦ s) θ)) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hg_unif hs0.le hs1 (ε / 2) (half_pos hε)
      filter_upwards [eventually_ge_atTop N] with n hn θ
      rw [dist_eq_norm, _root_.norm_sub_rev]
      exact (hN n hn _ fun i ↦ by
        rw [norm_polydiscRadialPoint_apply, abs_of_nonneg hs0.le]).trans_lt (half_lt_self hε)
    refine hunif.continuous ((Eventually.of_forall fun n ↦ ?_).frequently)
    exact (u n).continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
      (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ ⟨hs0.le, hs1⟩)
  have hg_cauchy : ∀ {s : ℝ}, 0 < s → s < 1 → ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ < s) →
      ∫ θ, cauchyKernel s z θ * gFun (polydiscRadialPoint (fun _ ↦ s) θ)
        ∂(polydiscTorusMeasure d) = gFun z := fun {s} hs0 hs1 z hz ↦ by
    have hz_mem : z ∈ unitPolydisc d := mem_unitPolydisc_iff.mpr fun i ↦ (hz i).trans hs1
    obtain ⟨N₀, hN₀⟩ := hg_unif hs0.le hs1 1 zero_lt_one
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hcont_k := continuous_cauchyKernel_torus hz
    obtain ⟨Mk, hMk⟩ := (isCompact_univ.image hcont_k.norm).isBounded.subset_closedBall 0
    have hMk_nn : 0 ≤ Mk := by
      have h0 : ‖cauchyKernel s z 0‖ ≤ Mk := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hMk ⟨0, mem_univ _, rfl⟩
      exact (_root_.norm_nonneg _).trans h0
    have hcont_g := hg_cont_torus hs0 hs1
    obtain ⟨Mg, hMg⟩ := (isCompact_univ.image hcont_g.norm).isBounded.subset_closedBall 0
    have hMg_nn : 0 ≤ Mg := by
      have h0 : ‖gFun (polydiscRadialPoint (fun _ ↦ s) 0)‖ ≤ Mg := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hMg ⟨0, mem_univ _, rfl⟩
      exact (_root_.norm_nonneg _).trans h0
    have hint_tend : Tendsto (fun n ↦
          ∫ θ, cauchyKernel s z θ * u (n + N₀) (polydiscRadialPoint (fun _ ↦ s) θ)
            ∂(polydiscTorusMeasure d))
        atTop (𝓝 (∫ θ, cauchyKernel s z θ * gFun (polydiscRadialPoint (fun _ ↦ s) θ)
            ∂(polydiscTorusMeasure d))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mk * (Mg + 1)) ?_
        (integrable_const _) ?_ ?_
      · intro n
        exact (hcont_k.mul ((u (n + N₀)).continuousOn.comp_continuous
          (continuous_polydiscRadialPoint _)
          (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ ⟨hs0.le, hs1⟩))).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun θ ↦ ?_
        rw [norm_mul]
        have hkθ : ‖cauchyKernel s z θ‖ ≤ Mk := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hMk ⟨θ, mem_univ _, rfl⟩
        have hgθ : ‖gFun (polydiscRadialPoint (fun _ ↦ s) θ)‖ ≤ Mg := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hMg ⟨θ, mem_univ _, rfl⟩
        have hdiff : ‖u (n + N₀) (polydiscRadialPoint (fun _ ↦ s) θ) -
            gFun (polydiscRadialPoint (fun _ ↦ s) θ)‖ ≤ 1 :=
          hN₀ (n + N₀) (Nat.le_add_left N₀ n) _ fun i ↦ by
            rw [norm_polydiscRadialPoint_apply, abs_of_nonneg hs0.le]
        have huθ : ‖u (n + N₀) (polydiscRadialPoint (fun _ ↦ s) θ)‖ ≤ Mg + 1 := by
          have htri : ‖u (n + N₀) (polydiscRadialPoint (fun _ ↦ s) θ)‖ ≤
              ‖u (n + N₀) (polydiscRadialPoint (fun _ ↦ s) θ) -
                gFun (polydiscRadialPoint (fun _ ↦ s) θ)‖ +
                ‖gFun (polydiscRadialPoint (fun _ ↦ s) θ)‖ := by
            simpa [sub_add_cancel] using _root_.norm_add_le
              (u (n + N₀) (polydiscRadialPoint (fun _ ↦ s) θ) -
                gFun (polydiscRadialPoint (fun _ ↦ s) θ))
              (gFun (polydiscRadialPoint (fun _ ↦ s) θ))
          linarith
        exact mul_le_mul hkθ huθ (_root_.norm_nonneg _) hMk_nn
      · refine Eventually.of_forall fun θ ↦ ?_
        have hmem := polydiscRadialPoint_mem_unitPolydisc (d := d)
          (r := fun _ ↦ s) (fun _ ↦ ⟨hs0.le, hs1⟩) θ
        exact tendsto_const_nhds.mul
          ((hg_tend _ hmem).comp (tendsto_add_atTop_nat N₀))
    have heq_n : ∀ n, ∫ θ, cauchyKernel s z θ * u (n + N₀) (polydiscRadialPoint (fun _ ↦ s) θ)
          ∂(polydiscTorusMeasure d) = u (n + N₀) z := fun n ↦
      cauchy_integral_polydisc hs0 hs1 (u (n + N₀)).differentiableOn hz
    simp_rw [heq_n] at hint_tend
    exact tendsto_nhds_unique hint_tend ((hg_tend z hz_mem).comp (tendsto_add_atTop_nat N₀))
  have hg_diff : DifferentiableOn ℂ gFun (unitPolydisc d) := by
    intro z hz
    have hrad : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i : Fin d, ‖z i‖ ≤ ρ := by
      by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ ‖z i‖) hne
        exact ⟨‖z i₀‖, _root_.norm_nonneg _, mem_unitPolydisc_iff.mp hz i₀,
          fun i ↦ hi₀ i (Finset.mem_univ i)⟩
      · refine ⟨0, le_rfl, zero_lt_one, fun i ↦ False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩
    obtain ⟨ρ, hρ0, hρ1, hzρ⟩ := hrad
    set s : ℝ := (ρ + 1) / 2 with hs_def
    have hs0 : 0 < s := by linarith [hs_def]
    have hs1 : s < 1 := by linarith [hs_def]
    let U : Set (Fin d → ℂ) := {w | ∀ i, ‖w i‖ < s}
    have hU_open : IsOpen U := by
      have hU_eq : U = ⋂ i : Fin d, {w : Fin d → ℂ | ‖w i‖ < s} := by
        ext w; simp [U]
      rw [hU_eq]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i).norm continuous_const
    have hzU : z ∈ U := fun i ↦ lt_of_le_of_lt (hzρ i) (by linarith [hs_def])
    have hdiff_int := differentiableOn_cauchyIntegral hs0 (hg_cont_torus hs0 hs1)
    have hdiff_at : DifferentiableAt ℂ
        (fun w ↦ ∫ θ, cauchyKernel s w θ * gFun (polydiscRadialPoint (fun _ ↦ s) θ)
          ∂(polydiscTorusMeasure d)) z :=
      hdiff_int.differentiableAt (hU_open.mem_nhds hzU)
    have heq_ev : (fun w ↦ ∫ θ, cauchyKernel s w θ * gFun (polydiscRadialPoint (fun _ ↦ s) θ)
          ∂(polydiscTorusMeasure d)) =ᶠ[𝓝 z] gFun :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨U, hU_open.mem_nhds hzU, fun w hw ↦ hg_cauchy hs0 hs1 w hw⟩
    exact (hdiff_at.congr_of_eventuallyEq heq_ev.symm).differentiableWithinAt
  have hmean_sub_le : ∀ {ε : ℝ}, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ r : Fin d → ℝ, (∀ i, r i ∈ Set.Ico (0 : ℝ) 1) →
        polydiscRadialMean p (fun z ↦ u n z - gFun z) r ≤ ε ^ p := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun n hn r hr ↦ ?_⟩
    have hrmax : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ ∀ i : Fin d, r i ≤ s := by
      by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ r hne
        exact ⟨r i₀, (hr i₀).1, (hr i₀).2, fun i ↦ hi₀ i (Finset.mem_univ i)⟩
      · refine ⟨0, le_rfl, zero_lt_one, fun i ↦ False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩
    obtain ⟨s, hs0, hs1, hrs⟩ := hrmax
    obtain ⟨N₁, hN₁⟩ := hg_unif hs0 hs1 1 zero_lt_one
    set M₀ : ℕ := max N N₁
    have hcont_un : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
        u n (polydiscRadialPoint r θ) :=
      (u n).continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
        (polydiscRadialPoint_mem_unitPolydisc hr)
    have hcont_g : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
        gFun (polydiscRadialPoint r θ) :=
      hg_diff.continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
        (polydiscRadialPoint_mem_unitPolydisc hr)
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    obtain ⟨M1, hM1⟩ :=
      (isCompact_univ.image (hcont_un.sub hcont_g).norm).isBounded.subset_closedBall 0
    have hM1_nn : 0 ≤ M1 := by
      have h0 : ‖u n (polydiscRadialPoint r 0) - gFun (polydiscRadialPoint r 0)‖ ≤ M1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM1 ⟨0, mem_univ _, rfl⟩
      exact (_root_.norm_nonneg _).trans h0
    have htend : Tendsto (fun m ↦ polydiscRadialMean p (u n - u (m + M₀)) r)
        atTop (𝓝 (polydiscRadialMean p (fun z ↦ u n z - gFun z) r)) := by
      simp_rw [polydiscRadialMean_def, sub_apply]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (M1 + 1) ^ p) ?_
        (integrable_const _) ?_ ?_
      · intro m
        have hcm : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
            u (m + M₀) (polydiscRadialPoint r θ) :=
          (u (m + M₀)).continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
            (polydiscRadialPoint_mem_unitPolydisc hr)
        exact ((hcont_un.sub hcm).norm.rpow_const fun _ ↦ Or.inr hp.le).aestronglyMeasurable
      · intro m
        refine Eventually.of_forall fun θ ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
        have h1 : ‖u n (polydiscRadialPoint r θ) - gFun (polydiscRadialPoint r θ)‖ ≤ M1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hM1 ⟨θ, mem_univ _, rfl⟩
        have h2 : ‖u (m + M₀) (polydiscRadialPoint r θ) - gFun (polydiscRadialPoint r θ)‖ ≤ 1 :=
          hN₁ (m + M₀) ((le_max_right N N₁).trans (Nat.le_add_left M₀ m)) _ fun i ↦ by
            rw [norm_polydiscRadialPoint_apply, abs_of_nonneg (hr i).1]; exact hrs i
        have htri : ‖u n (polydiscRadialPoint r θ) - u (m + M₀) (polydiscRadialPoint r θ)‖ ≤
            M1 + 1 := by
          have hsplit : u n (polydiscRadialPoint r θ) - u (m + M₀) (polydiscRadialPoint r θ) =
              (u n (polydiscRadialPoint r θ) - gFun (polydiscRadialPoint r θ)) -
                (u (m + M₀) (polydiscRadialPoint r θ) - gFun (polydiscRadialPoint r θ)) := by ring
          rw [hsplit]
          exact (norm_sub_le _ _).trans (by linarith)
        exact Real.rpow_le_rpow (_root_.norm_nonneg _) htri hp.le
      · refine Eventually.of_forall fun θ ↦ ?_
        have hmem := polydiscRadialPoint_mem_unitPolydisc hr θ
        exact ((tendsto_const_nhds.sub
          ((hg_tend _ hmem).comp (tendsto_add_atTop_nat M₀))).norm).rpow_const (Or.inr hp.le)
    refine le_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
    refine (polydiscRadialMean_le_norm_rpow (u n - u (m + M₀)) hr).trans ?_
    exact Real.rpow_le_rpow (norm_nonneg _)
      (hN n hn (m + M₀) ((le_max_left N N₁).trans (Nat.le_add_left M₀ m))).le hp.le
  have hg_bnd : SatisfiesPolydiscHardyBound p d gFun := by
    obtain ⟨N₁, hN₁⟩ := hmean_sub_le zero_lt_one
    rw [satisfiesPolydiscHardyBound_iff]
    refine ⟨max 1 ((2 : ℝ) ^ (p - 1)) * (‖u N₁‖ ^ p + 1), fun r hr ↦ ?_⟩
    have hsplit : ∀ θ : Fin d → AddCircle (1 : ℝ),
        ‖gFun (polydiscRadialPoint r θ)‖ ^ p ≤
          max 1 ((2 : ℝ) ^ (p - 1)) *
            (‖u N₁ (polydiscRadialPoint r θ)‖ ^ p +
              ‖u N₁ (polydiscRadialPoint r θ) - gFun (polydiscRadialPoint r θ)‖ ^ p) := fun θ ↦ by
      have heq : gFun (polydiscRadialPoint r θ) =
          u N₁ (polydiscRadialPoint r θ) -
            (u N₁ (polydiscRadialPoint r θ) - gFun (polydiscRadialPoint r θ)) := by ring
      have htri : ‖gFun (polydiscRadialPoint r θ)‖ ≤
          ‖u N₁ (polydiscRadialPoint r θ)‖ +
            ‖u N₁ (polydiscRadialPoint r θ) - gFun (polydiscRadialPoint r θ)‖ := by
        calc ‖gFun (polydiscRadialPoint r θ)‖
            = ‖u N₁ (polydiscRadialPoint r θ) -
                (u N₁ (polydiscRadialPoint r θ) - gFun (polydiscRadialPoint r θ))‖ :=
              congrArg norm heq
          _ ≤ ‖u N₁ (polydiscRadialPoint r θ)‖ +
                ‖u N₁ (polydiscRadialPoint r θ) - gFun (polydiscRadialPoint r θ)‖ :=
              norm_sub_le _ _
      have hrp := Real.rpow_le_rpow (_root_.norm_nonneg _) htri hp.le
      rcases le_total p 1 with hp1 | hp1
      · refine hrp.trans ((Real.rpow_add_le_add_rpow (_root_.norm_nonneg _)
          (_root_.norm_nonneg _) hp.le hp1).trans ?_)
        have hge1 : 1 ≤ max 1 ((2 : ℝ) ^ (p - 1)) := le_max_left _ _
        have hsum_nn : 0 ≤ ‖u N₁ (polydiscRadialPoint r θ)‖ ^ p +
            ‖u N₁ (polydiscRadialPoint r θ) - gFun (polydiscRadialPoint r θ)‖ ^ p := by positivity
        simpa [one_mul] using mul_le_mul_of_nonneg_right hge1 hsum_nn
      · lift ‖u N₁ (polydiscRadialPoint r θ)‖ to NNReal using _root_.norm_nonneg _ with a
        lift ‖u N₁ (polydiscRadialPoint r θ) - gFun (polydiscRadialPoint r θ)‖ to NNReal
          using _root_.norm_nonneg _ with b
        have hpow : ((a : ℝ) + (b : ℝ)) ^ p ≤ (2 : ℝ) ^ (p - 1) * ((a : ℝ) ^ p + (b : ℝ) ^ p) := by
          exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hp1
        exact hrp.trans (hpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    have hint1 : Integrable (fun θ ↦ ‖u N₁ (polydiscRadialPoint r θ)‖ ^ p)
        (polydiscTorusMeasure d) :=
      integrable_of_continuous_polydiscTorus
        (((u N₁).continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
          (polydiscRadialPoint_mem_unitPolydisc hr)).norm.rpow_const fun _ ↦ Or.inr hp.le)
    have hint2 : Integrable
        (fun θ ↦ ‖u N₁ (polydiscRadialPoint r θ) - gFun (polydiscRadialPoint r θ)‖ ^ p)
        (polydiscTorusMeasure d) :=
      integrable_of_continuous_polydiscTorus
        ((((u N₁).continuousOn.sub hg_diff.continuousOn).comp_continuous
          (continuous_polydiscRadialPoint r)
          (polydiscRadialPoint_mem_unitPolydisc hr)).norm.rpow_const fun _ ↦ Or.inr hp.le)
    have hintg : Integrable (fun θ ↦ ‖gFun (polydiscRadialPoint r θ)‖ ^ p)
        (polydiscTorusMeasure d) :=
      integrable_of_continuous_polydiscTorus
        ((hg_diff.continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
          (polydiscRadialPoint_mem_unitPolydisc hr)).norm.rpow_const fun _ ↦ Or.inr hp.le)
    rw [polydiscRadialMean_def]
    calc ∫ θ, ‖gFun (polydiscRadialPoint r θ)‖ ^ p ∂(polydiscTorusMeasure d)
        ≤ ∫ θ, max 1 ((2 : ℝ) ^ (p - 1)) *
            (‖u N₁ (polydiscRadialPoint r θ)‖ ^ p +
              ‖u N₁ (polydiscRadialPoint r θ) - gFun (polydiscRadialPoint r θ)‖ ^ p)
            ∂(polydiscTorusMeasure d) :=
          integral_mono hintg ((hint1.add hint2).const_mul _) hsplit
      _ = max 1 ((2 : ℝ) ^ (p - 1)) *
            (polydiscRadialMean p (u N₁) r +
              polydiscRadialMean p (fun z ↦ u N₁ z - gFun z) r) := by
          rw [integral_const_mul, integral_add hint1 hint2,
            polydiscRadialMean_def, polydiscRadialMean_def]
      _ ≤ max 1 ((2 : ℝ) ^ (p - 1)) * (‖u N₁‖ ^ p + 1) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (polydiscRadialMean_le_norm_rpow (u N₁) hr)
            ((hN₁ N₁ le_rfl r hr).trans_eq (Real.one_rpow p))) (by positivity)
  let g : PolydiscHardy p d := mkOfDifferentiableOn gFun hg_diff hg_bnd
  refine ⟨g, (nhds_hasBasis g).tendsto_right_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hmean_sub_le (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [norm_sub_rev]
  have hrpow : ‖u n - g‖ ^ p ≤ (ε / 2) ^ p := by
    have : Nonempty {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    rw [norm_rpow_eq_iSup]
    refine ciSup_le fun r ↦ ?_
    have hcongr : polydiscRadialMean p (u n - g) r.1 =
        polydiscRadialMean p (fun z ↦ u n z - gFun z) r.1 := by
      rw [polydiscRadialMean_def, polydiscRadialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [sub_apply, mkOfDifferentiableOn_apply_of_mem _ _
        (polydiscRadialPoint_mem_unitPolydisc r.2 θ)]
    rw [hcongr]
    exact hN n hn r.1 r.2
  have hle : ‖u n - g‖ ≤ ε / 2 := by
    calc ‖u n - g‖ = (‖u n - g‖ ^ p) ^ (1 / p) := (norm_rpow_inv_rpow _).symm
      _ ≤ ((ε / 2) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrpow (by positivity)
      _ = ε / 2 := by
          rw [← Real.rpow_mul (half_pos hε).le, mul_one_div_cancel hp.ne', Real.rpow_one]
  exact hle.trans_lt (half_lt_self hε)

end PolydiscHardy

end
