module

public import PaperLib.Geometry.Metric.ThinSpace.Projection

/-!
# Non-Compact Thin Metric Spaces

This module develops the macroscopic geometry of non-compact proper geodesic $(R, D)$-thin metric
spaces following Kapovitch–Wilking and Cucinotta–Mondino:
- Isometric inheritance of thinness (`Metric.IsThinSpace.of_isometry`) and sequential compactness
  extraction of limit metric rays and metric lines from unit-speed segments and rays in proper
  metric spaces (`Metric.exists_isMetricRay_tendsto_of_isMetricSegment`,
  `Metric.exists_isMetricLine_of_isMetricSegment_shift`,
  `Metric.exists_isMetricLine_of_isMetricRay_shift`), yielding a metric ray from any basepoint in
  every non-compact proper geodesic space (`Metric.exists_isMetricRay_from`).
- The ray separation bound (`Metric.IsThinSpace.exists_dist_lt_two_mul_of_continuousOn_ray`,
  `Metric.IsThinSpace.infDist_curve_le_two_mul_of_ray`) and its limit-ray consequence
  (`Metric.IsThinSpace.exists_dist_limitRay_le_two_mul`,
  `Metric.IsThinSpace.infDist_limitRay_le_two_mul`,
  `Metric.IsThinSpace.exists_isMetricRay_from_infDist_le_two_mul`).
- Existence of a metric line from two divergent metric rays
  (`Metric.IsThinSpace.exists_isMetricLine_of_areDivergentRays`).
- Bounded distance to any metric ray when no metric line exists
  (`Metric.IsThinSpace.exists_forall_infDist_ray_le_of_not_exists_isMetricLine`), the $10R$-ray
  neighborhood theorem
  (`Metric.IsThinSpace.exists_isMetricRay_infDist_lt_ten_mul_of_not_exists_isMetricLine`), and the
  unified line-or-ray dichotomy (`Metric.IsThinSpace.exists_isMetricLine_or_isMetricRay_nhd`).
- `[Nontrivial]` witnesses on the closed half-line `Set.Ici (0 : ℝ)` (non-compact proper geodesic
  $(R, D)$-thin space with no metric line) and on $\mathbb{R}$ (metric line case).

## Main declarations

- `Metric.IsThinSpace.of_isometry`
- `Metric.exists_isMetricRay_tendsto_of_isMetricSegment`,
  `Metric.exists_isMetricLine_of_isMetricSegment_shift`,
  `Metric.exists_isMetricLine_of_isMetricRay_shift`,
  `Metric.exists_isMetricRay_from`
- `Metric.IsThinSpace.exists_dist_lt_two_mul_of_continuousOn_ray`,
  `Metric.IsThinSpace.infDist_curve_le_two_mul_of_ray`,
  `Metric.IsThinSpace.exists_dist_limitRay_le_two_mul`,
  `Metric.IsThinSpace.infDist_limitRay_le_two_mul`,
  `Metric.IsThinSpace.exists_isMetricRay_from_infDist_le_two_mul`
- `Metric.IsThinSpace.exists_isMetricLine_of_areDivergentRays`
- `Metric.IsThinSpace.exists_forall_infDist_ray_le_of_not_exists_isMetricLine`,
  `Metric.IsThinSpace.exists_isMetricRay_infDist_lt_ten_mul_of_not_exists_isMetricLine`,
  `Metric.IsThinSpace.exists_isMetricLine_or_isMetricRay_nhd`
- `Metric.isThinSpace_Ici_zero`, `Metric.not_exists_isMetricLine_Ici_zero`,
  `Metric.noncompact_thinSpace_Ici_zero_witness`, `Metric.isMetricRay_Ici_zero_witness`,
  `Metric.isMetricLine_real_witness`
-/

public section

open Filter Set
open scoped Topology

namespace Metric

/-! ### Isometric inheritance of thinness -/

section ThinIsometry

/-- Being $(R, D)$-thin is inherited along any isometric embedding $f : X \to Y$. -/
theorem IsThinSpace.of_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y] {R D : ℝ}
    (hY : IsThinSpace R D Y) {f : X → Y} (hf : Isometry f) : IsThinSpace R D X := by
  rw [isThinSpace_iff]
  refine ⟨hY.D_pos, hY.twenty_mul_le, fun r L hr hL t ht x hx ↦ ?_⟩
  have hx_proj : r t ∈ metricProj (r '' Set.Icc 0 L) x := mem_metricProjPreimage_iff.1 hx
  have hfr_proj : (f ∘ r) t ∈ metricProj ((f ∘ r) '' Set.Icc 0 L) (f x) := by
    refine mem_metricProj_of_forall_dist_le ?_ ?_
    · obtain ⟨s, hs, hrs⟩ := (mem_metricProj_iff.1 hx_proj).1
      exact ⟨s, hs, congrArg f hrs⟩
    · rintro _ ⟨s, hs, rfl⟩
      simp only [Function.comp_apply, hf.dist_eq]
      exact dist_le_of_mem_metricProj hx_proj ⟨s, hs, rfl⟩
  have hlt : dist (f x) ((f ∘ r) t) < D :=
    hY.dist_lt_of_mem_metricProj_segment (hr.comp_isometry hf) hL ht hfr_proj
  rw [Function.comp_apply, hf.dist_eq, dist_eq_infDist_of_mem_metricProj hx_proj] at hlt
  exact hlt

end ThinIsometry

/-! ### Sequential compactness for $1$-Lipschitz curves and existence of metric rays -/

section LimitGeodesics

variable {X : Type*} [MetricSpace X]

/-- Pointwise subsequential compactness for equibounded $1$-Lipschitz curves $\mathbb{R} \to X$
in a proper metric space, obtained via Tychonoff compactness on $\mathbb{Q} \to X$ and
completeness of $X$. -/
private lemma exists_tendsto_of_lipschitz_one [ProperSpace X]
    {g : ℕ → ℝ → X} (hlip : ∀ n s t, dist (g n s) (g n t) ≤ |s - t|)
    {x₀ : X} {C : ℝ} (h0 : ∀ n, dist (g n 0) x₀ ≤ C) :
    ∃ (f : ℝ → X) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ t : ℝ, Tendsto (fun k ↦ g (φ k) t) atTop (𝓝 (f t)) := by
  let K : ℚ → Set X := fun q ↦ closedBall x₀ (C + |(q : ℝ)|)
  have hK_cpt : IsCompact (Set.univ.pi K) := isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  have hmem : ∀ n, (fun q : ℚ ↦ g n (q : ℝ)) ∈ Set.univ.pi K := fun n q _ ↦ by
    rw [mem_closedBall]
    calc dist (g n (q : ℝ)) x₀
        ≤ dist (g n (q : ℝ)) (g n 0) + dist (g n 0) x₀ := dist_triangle _ _ _
      _ ≤ |(q : ℝ) - 0| + C := add_le_add (hlip n q 0) (h0 n)
      _ = C + |(q : ℝ)| := by rw [sub_zero, add_comm]
  obtain ⟨fQ, -, φ, hφ_mono, hfQ⟩ := hK_cpt.tendsto_subseq hmem
  have hrat : ∀ q : ℚ, Tendsto (fun k ↦ g (φ k) (q : ℝ)) atTop (𝓝 (fQ q)) := fun q ↦
    (continuous_apply q).continuousAt.tendsto.comp hfQ
  have hcauchy : ∀ t : ℝ, CauchySeq (fun k ↦ g (φ k) t) := fun t ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show t - ε / 3 < t + ε / 3 by linarith)
    have htq : |t - (q : ℝ)| < ε / 3 := abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hrat q).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc dist (g (φ m) t) (g (φ n) t)
        ≤ dist (g (φ m) t) (g (φ m) q) + dist (g (φ m) q) (g (φ n) q) +
            dist (g (φ n) q) (g (φ n) t) := dist_triangle4 _ _ _ _
      _ ≤ |t - (q : ℝ)| + dist (g (φ m) q) (g (φ n) q) + |(q : ℝ) - t| :=
          add_le_add (add_le_add (hlip (φ m) t q) le_rfl) (hlip (φ n) q t)
      _ = 2 * |t - (q : ℝ)| + dist (g (φ m) q) (g (φ n) q) := by rw [abs_sub_comm (q : ℝ) t]; ring
      _ < 2 * (ε / 3) + ε / 3 := by linarith [hN m hm n hn]
      _ = ε := by ring
  choose f hf using fun t ↦ cauchySeq_tendsto_of_complete (hcauchy t)
  exact ⟨f, φ, hφ_mono, hf⟩

private lemma abs_clamp_sub_le (L a s t : ℝ) :
    |max 0 (min L (a + s)) - max 0 (min L (a + t))| ≤ |s - t| := by
  have hmin : ∀ x y : ℝ, |min L x - min L y| ≤ |x - y| := fun x y ↦ by
    rw [abs_le]
    rcases le_total L x with h | h <;> rcases le_total L y with h' | h' <;>
      simp only [min_eq_left, min_eq_right, h, h'] <;>
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  calc |max 0 (min L (a + s)) - max 0 (min L (a + t))|
      = |max (min L (a + s)) 0 - max (min L (a + t)) 0| := by rw [max_comm 0, max_comm 0]
    _ ≤ |min L (a + s) - min L (a + t)| := abs_max_sub_max_le_abs _ _ 0
    _ ≤ |(a + s) - (a + t)| := hmin (a + s) (a + t)
    _ = |s - t| := by rw [add_sub_add_left_eq_sub]

/-- In a proper metric space, any sequence of metric segments $\sigma_n : [0, L_n] \to X$ with
lengths $L_n \to \infty$ and bounded starting points $\sigma_n(0) \in \overline{B}_C(x_0)$ admits
a pointwise convergent subsequence whose limit is a metric ray. -/
theorem exists_isMetricRay_tendsto_of_isMetricSegment [ProperSpace X]
    {σ : ℕ → ℝ → X} {L : ℕ → ℝ} (hσ : ∀ n, IsMetricSegment (σ n) (L n))
    (hL : Tendsto L atTop atTop) {x₀ : X} {C : ℝ} (h0 : ∀ n, dist (σ n 0) x₀ ≤ C) :
    ∃ (r : ℝ → X) (φ : ℕ → ℕ), IsMetricRay r ∧ StrictMono φ ∧
      ∀ t ≥ 0, Tendsto (fun k ↦ σ (φ k) t) atTop (𝓝 (r t)) := by
  let g : ℕ → ℝ → X := fun n t ↦ σ n (max 0 (min (L n) t))
  have hlip : ∀ n s t, dist (g n s) (g n t) ≤ |s - t| := fun n s t ↦ by
    have hmem : ∀ u : ℝ, max 0 (min (L n) u) ∈ Set.Icc 0 (L n) := fun u ↦
      ⟨le_max_left _ _, max_le (hσ n).nonneg (min_le_left _ _)⟩
    rw [(hσ n).dist_eq (hmem s) (hmem t)]
    simpa only [zero_add] using abs_clamp_sub_le (L n) 0 s t
  have hg0 : ∀ n, dist (g n 0) x₀ ≤ C := fun n ↦ by
    have hclamp : max 0 (min (L n) 0) = 0 := by
      rw [min_eq_right (hσ n).nonneg, max_self]
    simpa only [g, hclamp] using h0 n
  obtain ⟨r, φ, hφ_mono, hr_lim⟩ := exists_tendsto_of_lipschitz_one hlip hg0
  have hLφ : Tendsto (fun k ↦ L (φ k)) atTop atTop := hL.comp hφ_mono.tendsto_atTop
  have hlim_σ : ∀ t ≥ 0, Tendsto (fun k ↦ σ (φ k) t) atTop (𝓝 (r t)) := fun t ht ↦ by
    refine (hr_lim t).congr' ?_
    filter_upwards [hLφ.eventually_ge_atTop t] with k hk
    simp only [g, min_eq_right hk, max_eq_right ht]
  have hray : IsMetricRay r := by
    rw [isMetricRay_iff]
    intro s hs t ht
    have hdist_lim : Tendsto (fun k ↦ dist (σ (φ k) s) (σ (φ k) t)) atTop (𝓝 (dist (r s) (r t))) :=
      (hlim_σ s hs).dist (hlim_σ t ht)
    have hev : ∀ᶠ k in atTop, dist (σ (φ k) s) (σ (φ k) t) = |s - t| := by
      filter_upwards [hLφ.eventually_ge_atTop (max s t)] with k hk
      exact (hσ (φ k)).dist_eq ⟨hs, (le_max_left s t).trans hk⟩ ⟨ht, (le_max_right s t).trans hk⟩
    exact tendsto_nhds_unique hdist_lim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  exact ⟨r, φ, hray, hφ_mono, hlim_σ⟩

/-- In a proper metric space, any sequence of metric segments $\sigma_n : [0, L_n] \to X$ with
shifted basepoints $a_n \in [0, L_n]$ satisfying $a_n \to \infty$, $L_n - a_n \to \infty$, and
$\sigma_n(a_n) \in \overline{B}_C(x_0)$ produces a metric line in $X$. -/
theorem exists_isMetricLine_of_isMetricSegment_shift [ProperSpace X]
    {σ : ℕ → ℝ → X} {L a : ℕ → ℝ} (hσ : ∀ n, IsMetricSegment (σ n) (L n))
    (ha_mem : ∀ n, a n ∈ Set.Icc 0 (L n)) (ha : Tendsto a atTop atTop)
    (hLa : Tendsto (fun n ↦ L n - a n) atTop atTop)
    {x₀ : X} {C : ℝ} (hcenter : ∀ n, dist (σ n (a n)) x₀ ≤ C) :
    ∃ l : ℝ → X, IsMetricLine l := by
  let g : ℕ → ℝ → X := fun n t ↦ σ n (max 0 (min (L n) (a n + t)))
  have hlip : ∀ n s t, dist (g n s) (g n t) ≤ |s - t| := fun n s t ↦ by
    have hmem : ∀ u : ℝ, max 0 (min (L n) (a n + u)) ∈ Set.Icc 0 (L n) := fun u ↦
      ⟨le_max_left _ _, max_le (hσ n).nonneg (min_le_left _ _)⟩
    rw [(hσ n).dist_eq (hmem s) (hmem t)]
    exact abs_clamp_sub_le (L n) (a n) s t
  have hg0 : ∀ n, dist (g n 0) x₀ ≤ C := fun n ↦ by
    have hclamp : max 0 (min (L n) (a n + 0)) = a n := by
      rw [add_zero, min_eq_right (ha_mem n).2, max_eq_right (ha_mem n).1]
    simpa only [g, hclamp] using hcenter n
  obtain ⟨l, φ, hφ_mono, hl_lim⟩ := exists_tendsto_of_lipschitz_one hlip hg0
  have haφ : Tendsto (fun k ↦ a (φ k)) atTop atTop := ha.comp hφ_mono.tendsto_atTop
  have hLaφ : Tendsto (fun k ↦ L (φ k) - a (φ k)) atTop atTop := hLa.comp hφ_mono.tendsto_atTop
  refine ⟨l, isMetricLine_iff.2 fun s t ↦ ?_⟩
  have hdist_lim : Tendsto (fun k ↦ dist (g (φ k) s) (g (φ k) t)) atTop (𝓝 (dist (l s) (l t))) :=
    (hl_lim s).dist (hl_lim t)
  have hev : ∀ᶠ k in atTop, dist (g (φ k) s) (g (φ k) t) = |s - t| := by
    filter_upwards [haφ.eventually_ge_atTop (max (-s) (-t)),
      hLaφ.eventually_ge_atTop (max s t)] with k hk₁ hk₂
    have hs_lo : 0 ≤ a (φ k) + s := by linarith [le_max_left (-s) (-t)]
    have hs_hi : a (φ k) + s ≤ L (φ k) := by linarith [le_max_left s t]
    have ht_lo : 0 ≤ a (φ k) + t := by linarith [le_max_right (-s) (-t)]
    have ht_hi : a (φ k) + t ≤ L (φ k) := by linarith [le_max_right s t]
    simp only [g, min_eq_right hs_hi, max_eq_right hs_lo, min_eq_right ht_hi, max_eq_right ht_lo]
    rw [(hσ (φ k)).dist_eq ⟨hs_lo, hs_hi⟩ ⟨ht_lo, ht_hi⟩, add_sub_add_left_eq_sub]
  exact tendsto_nhds_unique hdist_lim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- In a proper metric space, a sequence of metric rays $r_n$ with parameters $a_n \to \infty$
($a_n \ge 0$) whose shifted basepoints $r_n(a_n)$ remain in a closed ball $\overline{B}_C(x_0)$
produces a metric line in $X$. -/
theorem exists_isMetricLine_of_isMetricRay_shift [ProperSpace X]
    {r : ℕ → ℝ → X} {a : ℕ → ℝ} (hr : ∀ n, IsMetricRay (r n))
    (ha0 : ∀ n, 0 ≤ a n) (ha : Tendsto a atTop atTop)
    {x₀ : X} {C : ℝ} (hcenter : ∀ n, dist (r n (a n)) x₀ ≤ C) :
    ∃ l : ℝ → X, IsMetricLine l :=
  exists_isMetricLine_of_isMetricSegment_shift
    (L := fun n ↦ 2 * a n)
    (fun n ↦ (hr n).isMetricSegment_of_nonneg (by linarith [ha0 n]))
    (fun n ↦ ⟨ha0 n, by linarith [ha0 n]⟩)
    ha (by simpa only [two_mul, add_sub_cancel_right] using ha) hcenter

/-- **Existence of metric rays**: in any non-compact proper geodesic metric space, every point
$p \in X$ is the origin of a unit-speed metric ray $r : [0, \infty) \to X$. -/
theorem exists_isMetricRay_from [ProperSpace X] [TauCeti.IsGeodesicSpace X] [NoncompactSpace X]
    (p : X) : ∃ r : ℝ → X, IsMetricRay r ∧ r 0 = p := by
  have hex : ∀ n : ℕ, ∃ z : X, (n : ℝ) < dist p z := fun n ↦ by
    have hne : closedBall p (n : ℝ) ≠ Set.univ := (isCompact_closedBall p (n : ℝ)).ne_univ
    obtain ⟨z, hz⟩ : ∃ z : X, z ∉ closedBall p (n : ℝ) := by
      by_contra! hall
      exact hne (Set.eq_univ_of_forall hall)
    rw [mem_closedBall, not_le, dist_comm] at hz
    exact ⟨z, hz⟩
  choose z hz using hex
  choose σ hσ hσ0 _ using fun n ↦ exists_isMetricSegment_endpoints p (z n)
  have hL : Tendsto (fun n : ℕ ↦ dist p (z n)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hz n).le) tendsto_natCast_atTop_atTop
  obtain ⟨r, φ, hr, _, hlim⟩ :=
    exists_isMetricRay_tendsto_of_isMetricSegment hσ hL (x₀ := p) (C := 0)
      (fun n ↦ by rw [hσ0 n, dist_self])
  have hr0 : r 0 = p := by
    have hconst : Tendsto (fun k ↦ σ (φ k) 0) atTop (𝓝 p) := by
      simpa only [hσ0] using tendsto_const_nhds
    exact tendsto_nhds_unique (hlim 0 le_rfl) hconst
  exact ⟨r, hr, hr0⟩

end LimitGeodesics

/-! ### Ray separation bound and limit-ray $2R$-neighborhood -/

section RaySeparation

variable {X : Type*} [MetricSpace X]

/-- **Ray separation bound (curve point form)**: in an $(R, D)$-thin metric space, if $r$ is a
metric ray, $y \in X$ satisfies $d(y, r([0, \infty))) \ge D$, and $\gamma : [0, b] \to X$ is a
continuous curve from $\gamma(0) = r(t)$ ($t \ge 0$) to $\gamma(b) = y$, then for every
$s \in [0, t]$ there exists $\tau \in [0, b]$ with $d(r(s), \gamma(\tau)) < 2R$. -/
theorem IsThinSpace.exists_dist_lt_two_mul_of_continuousOn_ray {R D t b : ℝ}
    (hX : IsThinSpace R D X) {r γ : ℝ → X} (hr : IsMetricRay r) {y : X}
    (hy : D ≤ Metric.infDist y (r '' Set.Ici 0)) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hγ : ContinuousOn γ (Set.Icc 0 b)) (hγ0 : γ 0 = r t) (hγb : γ b = y)
    {s : ℝ} (hs : s ∈ Set.Icc 0 t) :
    ∃ τ ∈ Set.Icc 0 b, dist (r s) (γ τ) < 2 * R := by
  have hD : 0 < D := hX.D_pos
  have h20 : 20 * D ≤ R := hX.twenty_mul_le
  rcases le_or_gt t (R + 3 * D) with ht_le | ht_gt
  · refine ⟨0, ⟨le_rfl, hb⟩, ?_⟩
    rw [hγ0, hr.dist_eq hs.1 ht, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)]
    linarith [hs.1]
  · obtain ⟨q, hq_proj⟩ := hr.nonempty_metricProj y
    obtain ⟨u, hu_Icc, rfl⟩ := hX.metricProj_ray_subset_of_le_infDist hr hy hq_proj
    have hr0_proj : r t ∈ metricProj (r '' Set.Ici 0) (γ 0) :=
      hγ0.symm ▸ mem_metricProj_self (K := r '' Set.Ici 0) ⟨t, ht, rfl⟩
    have hnet := hX.metricProjImage_net_ray hr hb hγ (by linarith) hu_Icc hr0_proj (hγb ▸ hq_proj)
    have hnear : ∀ s' ∈ Set.Icc (R + 3 * D) t,
        ∃ τ ∈ Set.Icc 0 b, dist (r s') (γ τ) < 4 * D := fun s' hs' ↦ by
      obtain ⟨z, hz_img, hz_lt⟩ := hnet (r s') ⟨s', ⟨by linarith [hs'.1], hs'.2⟩, rfl⟩
      obtain ⟨_, ⟨τ, hτ, rfl⟩, hz_proj⟩ := mem_metricProjImage_iff.1 hz_img
      obtain ⟨w, hw0, rfl⟩ := (mem_metricProj_iff.1 hz_proj).1
      have hsw : |s' - w| < 3 * D := by
        rwa [hr.dist_eq (by linarith [hs'.1]) hw0] at hz_lt
      have hw_gt : R < w := by linarith [(abs_lt.1 hsw).2, hs'.1]
      have hγw : dist (γ τ) (r w) < D := by
        rw [dist_eq_infDist_of_mem_metricProj hz_proj]
        exact hX.infDist_ray_lt_of_mem_metricProj hr hw_gt hz_proj
      refine ⟨τ, hτ, ?_⟩
      calc dist (r s') (γ τ) ≤ dist (r s') (r w) + dist (r w) (γ τ) := dist_triangle _ _ _
        _ = dist (r s') (r w) + dist (γ τ) (r w) := by rw [dist_comm (r w)]
        _ < 3 * D + D := add_lt_add hz_lt hγw
        _ = 4 * D := by ring
    rcases le_or_gt (R + 3 * D) s with hs_ge | hs_lt
    · obtain ⟨τ, hτ, hτ_lt⟩ := hnear s ⟨hs_ge, hs.2⟩
      exact ⟨τ, hτ, by linarith⟩
    · obtain ⟨τ, hτ, hτ_lt⟩ := hnear (R + 3 * D) ⟨le_rfl, ht_gt.le⟩
      refine ⟨τ, hτ, ?_⟩
      have hdist_sr : dist (r s) (r (R + 3 * D)) = R + 3 * D - s := by
        rw [hr.dist_eq hs.1 (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
      calc dist (r s) (γ τ)
          ≤ dist (r s) (r (R + 3 * D)) + dist (r (R + 3 * D)) (γ τ) := dist_triangle _ _ _
        _ < (R + 3 * D - s) + 4 * D := by rw [hdist_sr]; linarith
        _ < 2 * R := by linarith [hs.1]

/-- **Ray separation bound (`infDist` form)**: under the hypotheses of
`Metric.IsThinSpace.exists_dist_lt_two_mul_of_continuousOn_ray`, every point $r(s)$ ($s \in [0, t]$)
lies at distance at most $2R$ from $\gamma([0, b])$. -/
theorem IsThinSpace.infDist_curve_le_two_mul_of_ray {R D t b : ℝ}
    (hX : IsThinSpace R D X) {r γ : ℝ → X} (hr : IsMetricRay r) {y : X}
    (hy : D ≤ Metric.infDist y (r '' Set.Ici 0)) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hγ : ContinuousOn γ (Set.Icc 0 b)) (hγ0 : γ 0 = r t) (hγb : γ b = y)
    {s : ℝ} (hs : s ∈ Set.Icc 0 t) :
    Metric.infDist (r s) (γ '' Set.Icc 0 b) ≤ 2 * R := by
  obtain ⟨τ, hτ, hτ_lt⟩ :=
    hX.exists_dist_lt_two_mul_of_continuousOn_ray hr hy ht hb hγ hγ0 hγb hs
  exact (infDist_le_dist_of_mem (s := γ '' Set.Icc 0 b) ⟨τ, hτ, rfl⟩).trans hτ_lt.le

/-- **Limit-ray $2R$-neighborhood (point form)**: in an $(R, D)$-thin metric space, if $r$ is a
metric ray, $y \in X$ satisfies $d(y, r([0, \infty))) \ge D$, and $r_y$ is a pointwise limit on
$[0, \infty)$ of metric segments $\gamma_j$ from $y$ to $r(t_j)$ with $t_j \to \infty$, then every
$r(s)$ ($s \ge 0$) lies within $2R$ of some point $r_y(a)$ ($a \ge 0$). -/
theorem IsThinSpace.exists_dist_limitRay_le_two_mul {R D : ℝ} (hX : IsThinSpace R D X)
    {r r_y : ℝ → X} (hr : IsMetricRay r) {y : X}
    (hy : D ≤ Metric.infDist y (r '' Set.Ici 0))
    {t L : ℕ → ℝ} {γ : ℕ → ℝ → X} (ht0 : ∀ j, 0 ≤ t j) (ht_top : Tendsto t atTop atTop)
    (hγ : ∀ j, IsMetricSegment (γ j) (L j))
    (hγ0 : ∀ j, γ j 0 = y) (hγL : ∀ j, γ j (L j) = r (t j))
    (hlim : ∀ a ≥ 0, Tendsto (fun j ↦ γ j a) atTop (𝓝 (r_y a)))
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ a ≥ 0, dist (r s) (r_y a) ≤ 2 * R := by
  have hR : 0 < R := hX.R_pos
  obtain ⟨N, hN⟩ := (ht_top.eventually_ge_atTop s).exists_forall_of_atTop
  have hnear : ∀ k : ℕ, ∃ a ∈ Set.Icc 0 (L (k + N)), dist (r s) (γ (k + N) a) < 2 * R := fun k ↦ by
    set j := k + N
    have hrev := (hγ j).reverse
    obtain ⟨τ, hτ, hτ_lt⟩ := hX.exists_dist_lt_two_mul_of_continuousOn_ray hr hy (ht0 j)
      (hγ j).nonneg hrev.continuousOn (by simp only [sub_zero, hγL j])
      (by simp only [sub_self, hγ0 j]) ⟨hs, hN j (Nat.le_add_left N k)⟩
    exact ⟨L j - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, hτ_lt⟩
  choose a ha_mem ha_lt using hnear
  set M : ℝ := dist y (r s) + 2 * R
  have ha_bdd : ∀ k : ℕ, a k ∈ Set.Icc 0 M := fun k ↦ by
    refine ⟨(ha_mem k).1, ?_⟩
    have hdist_a : a k = dist y (γ (k + N) (a k)) := by
      rw [← hγ0 (k + N), (hγ (k + N)).dist_eq ⟨le_rfl, (hγ (k + N)).nonneg⟩ (ha_mem k),
        zero_sub, abs_neg, abs_of_nonneg (ha_mem k).1]
    have htri := dist_triangle y (r s) (γ (k + N) (a k))
    linarith [ha_lt k]
  obtain ⟨a_inf, ha_inf_mem, φ, hφ_mono, ha_lim⟩ := isCompact_Icc.tendsto_subseq ha_bdd
  have hL_top : Tendsto (fun k ↦ L (φ k + N)) atTop atTop := by
    have ht_sub : Tendsto (fun k ↦ t (φ k + N)) atTop atTop :=
      ht_top.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
    refine tendsto_atTop_mono (fun k ↦ ?_)
      (ht_sub.atTop_add (tendsto_const_nhds (x := -dist y (r 0))))
    have hLeq : L (φ k + N) = dist y (r (t (φ k + N))) := by
      rw [← hγ0 (φ k + N), ← hγL (φ k + N), (hγ (φ k + N)).dist_endpoints]
    have htr : t (φ k + N) = dist (r 0) (r (t (φ k + N))) := by
      rw [hr.dist_eq le_rfl (ht0 (φ k + N)), zero_sub, abs_neg, abs_of_nonneg (ht0 (φ k + N))]
    linarith [dist_triangle (r 0) y (r (t (φ k + N))), dist_comm (r 0) y]
  have hγ_a_lim : Tendsto (fun k ↦ γ (φ k + N) (a (φ k))) atTop (𝓝 (r_y a_inf)) := by
    have hlim_sub : Tendsto (fun k ↦ γ (φ k + N) a_inf) atTop (𝓝 (r_y a_inf)) :=
      (hlim a_inf ha_inf_mem.1).comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
    rw [Metric.tendsto_nhds] at hlim_sub ha_lim ⊢
    intro ε hε
    filter_upwards [hlim_sub (ε / 2) (half_pos hε), ha_lim (ε / 2) (half_pos hε),
      hL_top.eventually_ge_atTop a_inf] with k hk₁ hk₂ hkL
    have hseg_d : dist (γ (φ k + N) (a (φ k))) (γ (φ k + N) a_inf) = |a (φ k) - a_inf| :=
      (hγ (φ k + N)).dist_eq (ha_mem (φ k)) ⟨ha_inf_mem.1, hkL⟩
    rw [Real.dist_eq] at hk₂
    calc dist (γ (φ k + N) (a (φ k))) (r_y a_inf)
        ≤ dist (γ (φ k + N) (a (φ k))) (γ (φ k + N) a_inf) +
            dist (γ (φ k + N) a_inf) (r_y a_inf) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by rw [hseg_d]; exact add_lt_add hk₂ hk₁
      _ = ε := add_halves ε
  refine ⟨a_inf, ha_inf_mem.1, ?_⟩
  exact le_of_tendsto (tendsto_const_nhds.dist hγ_a_lim)
    (Eventually.of_forall fun k ↦ (ha_lt (φ k)).le)

/-- **Limit-ray $2R$-neighborhood (`infDist` form)**: under the hypotheses of
`Metric.IsThinSpace.exists_dist_limitRay_le_two_mul`, the ray $r$ lies in the closed
$2R$-neighborhood of $r_y([0, \infty))$. -/
theorem IsThinSpace.infDist_limitRay_le_two_mul {R D : ℝ} (hX : IsThinSpace R D X)
    {r r_y : ℝ → X} (hr : IsMetricRay r) {y : X}
    (hy : D ≤ Metric.infDist y (r '' Set.Ici 0))
    {t L : ℕ → ℝ} {γ : ℕ → ℝ → X} (ht0 : ∀ j, 0 ≤ t j) (ht_top : Tendsto t atTop atTop)
    (hγ : ∀ j, IsMetricSegment (γ j) (L j))
    (hγ0 : ∀ j, γ j 0 = y) (hγL : ∀ j, γ j (L j) = r (t j))
    (hlim : ∀ a ≥ 0, Tendsto (fun j ↦ γ j a) atTop (𝓝 (r_y a)))
    {s : ℝ} (hs : 0 ≤ s) :
    Metric.infDist (r s) (r_y '' Set.Ici 0) ≤ 2 * R := by
  obtain ⟨a, ha0, ha_le⟩ :=
    hX.exists_dist_limitRay_le_two_mul hr hy ht0 ht_top hγ hγ0 hγL hlim hs
  exact (infDist_le_dist_of_mem (s := r_y '' Set.Ici 0) ⟨a, ha0, rfl⟩).trans ha_le

/-- In a proper geodesic $(R, D)$-thin metric space, given a metric ray $r$ and a point $y$ with
$d(y, r([0, \infty))) \ge D$, there exists a metric ray $r_y$ starting at $y$ whose closed
$2R$-neighborhood contains $r([0, \infty))$. -/
theorem IsThinSpace.exists_isMetricRay_from_infDist_le_two_mul [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {R D : ℝ} (hX : IsThinSpace R D X)
    {r : ℝ → X} (hr : IsMetricRay r) {y : X}
    (hy : D ≤ Metric.infDist y (r '' Set.Ici 0)) :
    ∃ r_y : ℝ → X, IsMetricRay r_y ∧ r_y 0 = y ∧
      ∀ s ≥ 0, Metric.infDist (r s) (r_y '' Set.Ici 0) ≤ 2 * R := by
  choose γ hγ hγ0 hγL using fun n : ℕ ↦ exists_isMetricSegment_endpoints y (r (n : ℝ))
  have hL_top : Tendsto (fun n : ℕ ↦ dist y (r (n : ℝ))) atTop atTop := by
    refine tendsto_atTop_mono (fun n : ℕ ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -dist y (r 0))))
    have h0n : (n : ℝ) = dist (r 0) (r (n : ℝ)) := by
      rw [hr.dist_eq le_rfl (Nat.cast_nonneg n), zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n)]
    linarith [dist_triangle (r 0) y (r (n : ℝ)), dist_comm (r 0) y]
  obtain ⟨r_y, φ, hr_y, hφ_mono, hlim⟩ :=
    exists_isMetricRay_tendsto_of_isMetricSegment hγ hL_top (x₀ := y) (C := 0)
      (fun n ↦ by rw [hγ0 n, dist_self])
  have hry0 : r_y 0 = y := by
    have hconst : Tendsto (fun k ↦ γ (φ k) 0) atTop (𝓝 y) := by
      simpa only [hγ0] using tendsto_const_nhds
    exact tendsto_nhds_unique (hlim 0 le_rfl) hconst
  refine ⟨r_y, hr_y, hry0, fun s hs ↦ ?_⟩
  exact hX.infDist_limitRay_le_two_mul hr hy
    (t := fun k ↦ (φ k : ℝ)) (L := fun k ↦ dist y (r (φ k : ℝ))) (γ := fun k ↦ γ (φ k))
    (fun k ↦ Nat.cast_nonneg (φ k))
    (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    (fun k ↦ hγ (φ k)) (fun k ↦ hγ0 (φ k)) (fun k ↦ hγL (φ k)) hlim hs

end RaySeparation

/-! ### Divergent rays force a metric line -/

section DivergentRaysLine

variable {X : Type*} [MetricSpace X]

/-- **Divergent rays yield a metric line**: if a proper geodesic $(R, D)$-thin metric space admits
two divergent metric rays, then it contains a metric line. -/
theorem IsThinSpace.exists_isMetricLine_of_areDivergentRays [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {R D : ℝ} (hX : IsThinSpace R D X)
    {r₁ r₂ : ℝ → X} (hdiv : AreDivergentRays r₁ r₂) :
    ∃ l : ℝ → X, IsMetricLine l := by
  obtain ⟨hr₁, hr₂, -⟩ := areDivergentRays_iff.1 hdiv
  obtain ⟨u, hu0, _, hu_top, hdist_top⟩ := hdiv.exists_strictMono_tendsto
  have hinf_ge : ∀ n : ℕ,
      (dist (r₁ (u n)) (r₂ (u n)) - dist (r₁ 0) (r₂ 0)) / 2 ≤
        Metric.infDist (r₂ (u n)) (r₁ '' Set.Ici 0) := fun n ↦ by
    rw [le_infDist (s := r₁ '' Set.Ici 0) ⟨r₁ 0, 0, le_rfl, rfl⟩]
    rintro _ ⟨s, hs, rfl⟩
    have h0s : s = dist (r₁ 0) (r₁ s) := by
      rw [hr₁.dist_eq le_rfl hs, zero_sub, abs_neg, abs_of_nonneg hs]
    have h0u : u n = dist (r₂ 0) (r₂ (u n)) := by
      rw [hr₂.dist_eq le_rfl (hu0 n), zero_sub, abs_neg, abs_of_nonneg (hu0 n)]
    have hsu_abs : |u n - s| ≤ dist (r₁ 0) (r₂ 0) + dist (r₂ (u n)) (r₁ s) := by
      rw [abs_le]
      constructor
      · have htri := dist_triangle4 (r₁ 0) (r₂ 0) (r₂ (u n)) (r₁ s)
        linarith
      · have htri := dist_triangle4 (r₂ 0) (r₁ 0) (r₁ s) (r₂ (u n))
        rw [dist_comm (r₂ 0) (r₁ 0), dist_comm (r₁ s) (r₂ (u n))] at htri
        linarith
    have htri_u := dist_triangle (r₁ (u n)) (r₁ s) (r₂ (u n))
    rw [hr₁.dist_eq (hu0 n) hs, dist_comm (r₁ s) (r₂ (u n))] at htri_u
    linarith
  have hinf_top : Tendsto (fun n ↦ Metric.infDist (r₂ (u n)) (r₁ '' Set.Ici 0)) atTop atTop :=
    tendsto_atTop_mono hinf_ge
      ((hdist_top.atTop_add (tendsto_const_nhds (x := -dist (r₁ 0) (r₂ 0)))).atTop_div_const
        zero_lt_two)
  obtain ⟨N, hN⟩ := (hinf_top.eventually_ge_atTop D).exists_forall_of_atTop
  let t : ℕ → ℝ := fun k ↦ u (k + N)
  have ht0 : ∀ k, 0 ≤ t k := fun k ↦ hu0 (k + N)
  have ht_top : Tendsto t atTop atTop := hu_top.comp (tendsto_add_atTop_nat N)
  choose σ hσ hσ0 hσL using fun k ↦ exists_isMetricSegment_endpoints (r₁ (t k)) (r₂ (t k))
  have hmid : ∀ k : ℕ, ∃ a ∈ Set.Icc 0 (dist (r₁ (t k)) (r₂ (t k))),
      dist (r₁ 0) (σ k a) < 2 * R := fun k ↦
    hX.exists_dist_lt_two_mul_of_continuousOn_ray hr₁ (hN (k + N) (Nat.le_add_left N k))
      (ht0 k) (hσ k).nonneg (hσ k).continuousOn (hσ0 k) (hσL k) ⟨le_rfl, ht0 k⟩
  choose a ha_mem ha_lt using hmid
  have ha_top : Tendsto a atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_)
      (ht_top.atTop_add (tendsto_const_nhds (x := -(2 * R))))
    have ha_eq : a k = dist (r₁ (t k)) (σ k (a k)) := by
      rw [← hσ0 k, (hσ k).dist_eq ⟨le_rfl, (hσ k).nonneg⟩ (ha_mem k),
        zero_sub, abs_neg, abs_of_nonneg (ha_mem k).1]
    have h0t : t k = dist (r₁ (t k)) (r₁ 0) := by
      rw [hr₁.dist_eq (ht0 k) le_rfl, sub_zero, abs_of_nonneg (ht0 k)]
    linarith [dist_triangle (r₁ (t k)) (σ k (a k)) (r₁ 0), dist_comm (σ k (a k)) (r₁ 0), ha_lt k]
  have hLa_top : Tendsto (fun k ↦ dist (r₁ (t k)) (r₂ (t k)) - a k) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_)
      (ht_top.atTop_add (tendsto_const_nhds (x := -(dist (r₁ 0) (r₂ 0) + 2 * R))))
    have hLa_eq : dist (r₁ (t k)) (r₂ (t k)) - a k = dist (σ k (a k)) (r₂ (t k)) := by
      have h := (hσ k).dist_eq (ha_mem k) ⟨(hσ k).nonneg, le_rfl⟩
      rw [hσL k, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (ha_mem k).2)] at h
      exact h.symm
    have h0t : t k = dist (r₂ 0) (r₂ (t k)) := by
      rw [hr₂.dist_eq le_rfl (ht0 k), zero_sub, abs_neg, abs_of_nonneg (ht0 k)]
    have htri := dist_triangle4 (r₂ 0) (r₁ 0) (σ k (a k)) (r₂ (t k))
    rw [dist_comm (r₂ 0) (r₁ 0)] at htri
    linarith [ha_lt k]
  exact exists_isMetricLine_of_isMetricSegment_shift hσ ha_mem ha_top hLa_top
    (x₀ := r₁ 0) (C := 2 * R) (fun k ↦ by rw [dist_comm]; exact (ha_lt k).le)

end DivergentRaysLine

/-! ### Macroscopic structure of non-compact thin spaces -/

section NoncompactStructure

variable {X : Type*} [MetricSpace X]

/-- In a proper geodesic $(R, D)$-thin metric space containing no metric line, the distance from
every point of $X$ to any given metric ray $r$ is uniformly bounded. -/
theorem IsThinSpace.exists_forall_infDist_ray_le_of_not_exists_isMetricLine [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {R D : ℝ} (hX : IsThinSpace R D X)
    (hno : ¬ ∃ l : ℝ → X, IsMetricLine l) {r : ℝ → X} (hr : IsMetricRay r) :
    ∃ M : ℝ, ∀ x : X, Metric.infDist x (r '' Set.Ici 0) ≤ M := by
  by_contra! hunb
  have hex : ∀ n : ℕ, ∃ p : X, max D (n : ℝ) < Metric.infDist p (r '' Set.Ici 0) :=
    fun n ↦ hunb (max D (n : ℝ))
  choose p hp using hex
  have hpD : ∀ n : ℕ, D ≤ Metric.infDist (p n) (r '' Set.Ici 0) :=
    fun n ↦ (le_max_left D (n : ℝ)).trans (hp n).le
  choose r_n hr_n hr_n0 hr_n_near using fun n ↦
    hX.exists_isMetricRay_from_infDist_le_two_mul hr (hpD n)
  have hmid : ∀ n : ℕ, ∃ a ≥ 0, dist (r 0) (r_n n a) ≤ 2 * R := fun n ↦ by
    obtain ⟨q, hq_proj⟩ := (hr_n n).nonempty_metricProj (r 0)
    obtain ⟨a, ha0, rfl⟩ := (mem_metricProj_iff.1 hq_proj).1
    exact ⟨a, ha0, (dist_eq_infDist_of_mem_metricProj hq_proj).le.trans (hr_n_near n 0 le_rfl)⟩
  choose a ha0 ha_le using hmid
  have ha_top : Tendsto a atTop atTop := by
    refine tendsto_atTop_mono (fun n : ℕ ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -(2 * R))))
    have ha_eq : a n = dist (p n) (r_n n (a n)) := by
      rw [← hr_n0 n, (hr_n n).dist_eq le_rfl (ha0 n), zero_sub, abs_neg, abs_of_nonneg (ha0 n)]
    have hinf_le : Metric.infDist (p n) (r '' Set.Ici 0) ≤ dist (p n) (r 0) :=
      infDist_le_dist_of_mem ⟨0, le_rfl, rfl⟩
    have htri := dist_triangle (p n) (r_n n (a n)) (r 0)
    rw [dist_comm (r_n n (a n)) (r 0)] at htri
    linarith [le_max_right D (n : ℝ), hp n, ha_le n]
  exact hno (exists_isMetricLine_of_isMetricRay_shift hr_n ha0 ha_top
    (x₀ := r 0) (C := 2 * R) (fun n ↦ by rw [dist_comm]; exact ha_le n))

/-- **Macroscopic structure of line-free non-compact thin spaces**: every non-compact proper
geodesic $(R, D)$-thin metric space containing no metric line admits a metric ray $r$ whose open
$10R$-neighborhood contains $X$. -/
theorem IsThinSpace.exists_isMetricRay_infDist_lt_ten_mul_of_not_exists_isMetricLine
    [ProperSpace X] [TauCeti.IsGeodesicSpace X] [NoncompactSpace X]
    {R D : ℝ} (hX : IsThinSpace R D X) (hno : ¬ ∃ l : ℝ → X, IsMetricLine l) :
    ∃ r : ℝ → X, IsMetricRay r ∧ ∀ x : X, Metric.infDist x (r '' Set.Ici 0) < 10 * R := by
  have hD : 0 < D := hX.D_pos
  have h20 : 20 * D ≤ R := hX.twenty_mul_le
  have hR : 0 < R := hX.R_pos
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact noncompact_univ X Set.subsingleton_of_subsingleton.isCompact
  obtain ⟨x₀⟩ := hne
  obtain ⟨r₀, hr₀, -⟩ := exists_isMetricRay_from x₀
  by_cases h10 : ∀ x : X, Metric.infDist x (r₀ '' Set.Ici 0) < 10 * R
  · exact ⟨r₀, hr₀, h10⟩
  push Not at h10
  obtain ⟨x_far, hx_far⟩ := h10
  obtain ⟨B, hB⟩ := hX.exists_forall_infDist_ray_le_of_not_exists_isMetricLine hno hr₀
  set S : Set ℝ := Set.range fun x : X ↦ Metric.infDist x (r₀ '' Set.Ici 0)
  have hS_ne : S.Nonempty := ⟨Metric.infDist x_far (r₀ '' Set.Ici 0), x_far, rfl⟩
  have hS_bdd : BddAbove S := ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x⟩
  set M : ℝ := sSup S
  have hM_ge : 10 * R ≤ M := hx_far.trans (le_csSup hS_bdd ⟨x_far, rfl⟩)
  have hle_M : ∀ x : X, Metric.infDist x (r₀ '' Set.Ici 0) ≤ M :=
    fun x ↦ le_csSup hS_bdd ⟨x, rfl⟩
  have hseq : ∀ n : ℕ, ∃ y : X,
      max (9 * R) (M - 1 / ((n : ℝ) + 1)) < Metric.infDist y (r₀ '' Set.Ici 0) := fun n ↦ by
    have hlt : max (9 * R) (M - 1 / ((n : ℝ) + 1)) < M :=
      max_lt (by linarith) (sub_lt_self M (by positivity))
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨y, hy⟩
  choose yseq hyseq using hseq
  have hy_ball : ∀ n : ℕ, yseq n ∈ closedBall (r₀ 0) (M + R) := fun n ↦ by
    have hyD : D ≤ Metric.infDist (yseq n) (r₀ '' Set.Ici 0) :=
      le_trans (by linarith) ((le_max_left (9 * R) _).trans (hyseq n).le)
    obtain ⟨q, hq_proj⟩ := hr₀.nonempty_metricProj (yseq n)
    obtain ⟨u, hu, rfl⟩ := hX.metricProj_ray_subset_of_le_infDist hr₀ hyD hq_proj
    have h0u : dist (r₀ u) (r₀ 0) = u := by
      rw [hr₀.dist_eq hu.1 le_rfl, sub_zero, abs_of_nonneg hu.1]
    rw [mem_closedBall]
    calc dist (yseq n) (r₀ 0)
        ≤ dist (yseq n) (r₀ u) + dist (r₀ u) (r₀ 0) := dist_triangle _ _ _
      _ = Metric.infDist (yseq n) (r₀ '' Set.Ici 0) + u := by
          rw [dist_eq_infDist_of_mem_metricProj hq_proj, h0u]
      _ ≤ M + R := add_le_add (hle_M (yseq n)) hu.2
  obtain ⟨y, -, φ, hφ_mono, hy_lim⟩ := (isCompact_closedBall (r₀ 0) (M + R)).tendsto_subseq hy_ball
  have hy_M : Metric.infDist y (r₀ '' Set.Ici 0) = M := by
    have hinf_lim : Tendsto (fun k ↦ Metric.infDist (yseq (φ k)) (r₀ '' Set.Ici 0)) atTop
        (𝓝 (Metric.infDist y (r₀ '' Set.Ici 0))) :=
      (continuous_infDist_pt (r₀ '' Set.Ici 0)).continuousAt.tendsto.comp hy_lim
    have hlow_lim : Tendsto (fun k : ℕ ↦ M - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 M) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    refine le_antisymm (hle_M y) (le_of_tendsto_of_tendsto hlow_lim hinf_lim ?_)
    exact Eventually.of_forall fun k ↦ (le_max_right (9 * R) _).trans (hyseq (φ k)).le
  obtain ⟨r_y, hr_y, hry0, hry_near⟩ :=
    hX.exists_isMetricRay_from_infDist_le_two_mul hr₀ (by linarith)
  refine ⟨r_y, hr_y, fun y' ↦ ?_⟩
  by_contra! hy'_ge
  obtain ⟨q₀, hq₀_proj⟩ := hr₀.nonempty_metricProj y'
  obtain ⟨t_γ, ht_γ, rfl⟩ := (mem_metricProj_iff.1 hq₀_proj).1
  obtain ⟨γ, hγ, hγ0, hγL⟩ := exists_isMetricSegment_endpoints (r₀ t_γ) y'
  set L_γ : ℝ := dist (r₀ t_γ) y'
  have hL_γ_eq : L_γ = Metric.infDist y' (r₀ '' Set.Ici 0) := by
    dsimp [L_γ]; rw [dist_comm]; exact dist_eq_infDist_of_mem_metricProj hq₀_proj
  obtain ⟨q₁, hq₁_proj⟩ := hr_y.nonempty_metricProj (r₀ t_γ)
  obtain ⟨s₀, hs₀, rfl⟩ := (mem_metricProj_iff.1 hq₁_proj).1
  have hs₀_ge : 8 * R ≤ s₀ := by
    have hs₀_eq : s₀ = dist y (r_y s₀) := by
      rw [← hry0, hr_y.dist_eq le_rfl hs₀, zero_sub, abs_neg, abs_of_nonneg hs₀]
    have hy_r0 : M ≤ dist y (r₀ t_γ) := hy_M ▸ infDist_le_dist_of_mem ⟨t_γ, ht_γ, rfl⟩
    have hr0_ry : dist (r₀ t_γ) (r_y s₀) ≤ 2 * R :=
      (dist_eq_infDist_of_mem_metricProj hq₁_proj).le.trans (hry_near t_γ ht_γ)
    linarith [dist_triangle y (r_y s₀) (r₀ t_γ), dist_comm (r_y s₀) (r₀ t_γ)]
  obtain ⟨q₂, hq₂_proj⟩ := hr_y.nonempty_metricProj y'
  obtain ⟨u, hu_Icc, rfl⟩ := hX.metricProj_ray_subset_of_le_infDist hr_y (by linarith) hq₂_proj
  have hnet := hX.metricProjImage_net_ray hr_y hγ.nonneg hγ.continuousOn (by linarith) hu_Icc
    (hγ0.symm ▸ hq₁_proj) (hγL.symm ▸ hq₂_proj)
  obtain ⟨z, hz_img, hz_lt⟩ := hnet (r_y (R + 3 * D))
    ⟨R + 3 * D, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨_, ⟨τ, hτ, rfl⟩, hz_proj⟩ := mem_metricProjImage_iff.1 hz_img
  obtain ⟨w, hw0, rfl⟩ := (mem_metricProj_iff.1 hz_proj).1
  have hsw : |R + 3 * D - w| < 3 * D := by
    rwa [hr_y.dist_eq (by linarith) hw0] at hz_lt
  have hw_gt : R < w := by linarith [(abs_lt.1 hsw).2]
  have hγw : dist (γ τ) (r_y w) < D := by
    rw [dist_eq_infDist_of_mem_metricProj hz_proj]
    exact hX.infDist_ray_lt_of_mem_metricProj hr_y hw_gt hz_proj
  have hp₁_close : dist (γ τ) (r_y R) < 7 * D := by
    have hR3 : dist (r_y (R + 3 * D)) (r_y R) = 3 * D := by
      rw [hr_y.dist_eq (by linarith) hR.le, add_sub_cancel_left, abs_of_pos (by positivity)]
    calc dist (γ τ) (r_y R)
        ≤ dist (γ τ) (r_y w) + dist (r_y w) (r_y (R + 3 * D)) +
            dist (r_y (R + 3 * D)) (r_y R) := dist_triangle4 _ _ _ _
      _ = dist (γ τ) (r_y w) + dist (r_y (R + 3 * D)) (r_y w) + 3 * D := by
          rw [dist_comm (r_y w), hR3]
      _ < D + 3 * D + 3 * D := by linarith
      _ = 7 * D := by ring
  have hlen_split : L_γ = dist (r₀ t_γ) (γ τ) + dist (γ τ) y' := by
    rw [← hγ0, ← hγL,
      hγ.dist_eq ⟨le_rfl, hγ.nonneg⟩ hτ, hγ.dist_eq hτ ⟨hγ.nonneg, le_rfl⟩,
      zero_sub, abs_neg, abs_of_nonneg hτ.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hτ.2)]
    ring
  have hd_left : M - R - 7 * D < dist (r₀ t_γ) (γ τ) := by
    have hy_r0 : M ≤ dist y (r₀ t_γ) := hy_M ▸ infDist_le_dist_of_mem ⟨t_γ, ht_γ, rfl⟩
    have hy_ryR : dist y (r_y R) = R := by
      rw [← hry0, hr_y.dist_eq le_rfl hR.le, zero_sub, abs_neg, abs_of_nonneg hR.le]
    have htri := dist_triangle4 y (r_y R) (γ τ) (r₀ t_γ)
    rw [dist_comm (r_y R) (γ τ), dist_comm (γ τ) (r₀ t_γ)] at htri
    linarith
  have hd_right : 10 * R - 7 * D < dist (γ τ) y' := by
    have hy'_ryR : 10 * R ≤ dist y' (r_y R) :=
      hy'_ge.trans (infDist_le_dist_of_mem ⟨R, hR.le, rfl⟩)
    have htri := dist_triangle y' (γ τ) (r_y R)
    rw [dist_comm y' (γ τ)] at htri
    linarith
  have hL_le_M : L_γ ≤ M := hL_γ_eq ▸ hle_M y'
  linarith

/-- **Unified non-compact thin space dichotomy**: every non-compact proper geodesic $(R, D)$-thin
metric space either contains a metric line whose open $D$-neighborhood contains $X$, or contains a
metric ray whose open $10R$-neighborhood contains $X$. -/
theorem IsThinSpace.exists_isMetricLine_or_isMetricRay_nhd [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] [NoncompactSpace X] {R D : ℝ} (hX : IsThinSpace R D X) :
    (∃ l : ℝ → X, IsMetricLine l ∧ ∀ x : X, Metric.infDist x (Set.range l) < D) ∨
    (∃ r : ℝ → X, IsMetricRay r ∧ ∀ x : X, Metric.infDist x (r '' Set.Ici 0) < 10 * R) := by
  by_cases hline : ∃ l : ℝ → X, IsMetricLine l
  · obtain ⟨l, hl⟩ := hline
    exact Or.inl ⟨l, hl, hX.infDist_range_lt_of_isMetricLine hl⟩
  · exact Or.inr (hX.exists_isMetricRay_infDist_lt_ten_mul_of_not_exists_isMetricLine hline)

end NoncompactStructure

/-! ### `[Nontrivial]` witnesses on $[0, \infty)$ and $\mathbb{R}$ -/

section Witnesses

/-- The closed half-line $[0, \infty) \subseteq \mathbb{R}$ is $(R, D)$-thin for all $D > 0$ and
$20 D \le R$. -/
theorem isThinSpace_Ici_zero {R D : ℝ} (hD : 0 < D) (hR : 20 * D ≤ R) :
    IsThinSpace R D (Set.Ici (0 : ℝ)) :=
  (isThinSpace_real hD hR).of_isometry isometry_subtype_coe

private lemma properSpace_Ici_zero : ProperSpace (Set.Ici (0 : ℝ)) :=
  ProperSpace.of_isClosed isClosed_Ici

private lemma noncompactSpace_Ici_zero : NoncompactSpace (Set.Ici (0 : ℝ)) := by
  rw [← not_compactSpace_iff]
  intro hc
  obtain ⟨C, hC⟩ :=
    (isCompact_univ (X := Set.Ici (0 : ℝ))).isBounded.subset_closedBall ⟨0, le_rfl⟩
  have hmem : (⟨max 0 (C + 1), le_max_left _ _⟩ : Set.Ici (0 : ℝ)) ∈
      closedBall (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) C := hC (mem_univ _)
  rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg (le_max_left 0 (C + 1))] at hmem
  linarith [le_max_right (0 : ℝ) (C + 1)]

private lemma isGeodesicSpace_Ici_zero : TauCeti.IsGeodesicSpace (Set.Ici (0 : ℝ)) := by
  refine ⟨fun x y ↦ ?_⟩
  let γ : ℝ → Set.Ici (0 : ℝ) := fun t ↦
    ⟨max 0 ((1 - t) * x.1 + t * y.1), le_max_left _ _⟩
  refine ⟨γ, ?_⟩
  have hval : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 = (1 - t) * x.1 + t * y.1 := fun t ht ↦
    max_eq_right (add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) x.2) (mul_nonneg ht.1 y.2))
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, fun s hs t ht ↦ ?_⟩
  · simp [hval 0 ⟨le_rfl, zero_le_one⟩]
  · simp [hval 1 ⟨zero_le_one, le_rfl⟩]
  · rw [Subtype.dist_eq, Subtype.dist_eq, hval s hs, hval t ht, Real.dist_eq, Real.dist_eq]
    have heq : (1 - s) * x.1 + s * y.1 - ((1 - t) * x.1 + t * y.1) = -(s - t) * (x.1 - y.1) := by
      ring
    rw [heq, abs_mul, abs_neg]

/-- The closed half-line $[0, \infty)$ contains no metric line. -/
theorem not_exists_isMetricLine_Ici_zero :
    ¬ ∃ l : ℝ → Set.Ici (0 : ℝ), IsMetricLine l := by
  rintro ⟨l, hl⟩
  have hdist := isMetricLine_iff.1 hl
  set a : ℝ := (l 0).1
  have ha : 0 ≤ a := (l 0).2
  have hpos : (l (a + 1)).1 = 2 * a + 1 := by
    have hd := hdist (a + 1) 0
    have hge : 0 ≤ (l (a + 1)).1 := (l (a + 1)).2
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (a := a + 1) (by linarith)] at hd
    rcases (abs_eq (by linarith)).1 hd with h₁ | h₂
    · linarith
    · linarith
  have hneg : (l (-(a + 1))).1 = 2 * a + 1 := by
    have hd := hdist (-(a + 1)) 0
    have hge : 0 ≤ (l (-(a + 1))).1 := (l (-(a + 1))).2
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_neg,
      abs_of_pos (a := a + 1) (by linarith)] at hd
    rcases (abs_eq (by linarith)).1 hd with h₁ | h₂
    · linarith
    · linarith
  have h0 := hdist (a + 1) (-(a + 1))
  rw [Subtype.dist_eq, Real.dist_eq, hpos, hneg, sub_self, abs_zero] at h0
  rw [sub_neg_eq_add, abs_of_pos (by linarith)] at h0
  linarith

/-- **Positive ray-only `[Nontrivial]` witness**: on $[0, \infty)$ (a non-compact proper geodesic
$(R, D)$-thin space with no metric line), the identity ray $t \mapsto \max(0, t)$ has $0$-distance
(hence $< 10R$) to every point. -/
theorem isMetricRay_Ici_zero_witness {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ → Set.Ici (0 : ℝ), IsMetricRay r ∧
      ∀ x : Set.Ici (0 : ℝ), Metric.infDist x (r '' Set.Ici 0) < 10 * R := by
  let r : ℝ → Set.Ici (0 : ℝ) := fun t ↦ ⟨max 0 t, le_max_left 0 t⟩
  refine ⟨r, isMetricRay_iff.2 fun s hs t ht ↦ ?_, fun x ↦ ?_⟩
  · rw [Subtype.dist_eq, Real.dist_eq]
    simp only [r, max_eq_right hs, max_eq_right ht]
  · have hx_mem : x ∈ r '' Set.Ici 0 :=
      ⟨x.1, x.2, Subtype.ext (max_eq_right x.2)⟩
    rw [infDist_zero_of_mem hx_mem]
    linarith

/-- **Non-vacuity witness for the line-free non-compact branch**: the closed half-line
$[0, \infty)$ is a nontrivial non-compact proper geodesic $(R, D)$-thin metric space containing no
metric line, realizing the ray branch of
`Metric.IsThinSpace.exists_isMetricLine_or_isMetricRay_nhd`. -/
theorem noncompact_thinSpace_Ici_zero_witness {R D : ℝ} (hD : 0 < D) (hR : 20 * D ≤ R) :
    Nontrivial (Set.Ici (0 : ℝ)) ∧ ProperSpace (Set.Ici (0 : ℝ)) ∧
      NoncompactSpace (Set.Ici (0 : ℝ)) ∧ TauCeti.IsGeodesicSpace (Set.Ici (0 : ℝ)) ∧
      IsThinSpace R D (Set.Ici (0 : ℝ)) ∧ (¬ ∃ l : ℝ → Set.Ici (0 : ℝ), IsMetricLine l) ∧
      ∃ r : ℝ → Set.Ici (0 : ℝ), IsMetricRay r ∧
        ∀ x : Set.Ici (0 : ℝ), Metric.infDist x (r '' Set.Ici 0) < 10 * R := by
  have hnt : Nontrivial (Set.Ici (0 : ℝ)) :=
    ⟨⟨0, le_rfl⟩, ⟨1, zero_le_one⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) hR
  exact ⟨hnt, properSpace_Ici_zero, noncompactSpace_Ici_zero, isGeodesicSpace_Ici_zero,
    isThinSpace_Ici_zero hD hR, not_exists_isMetricLine_Ici_zero,
    isMetricRay_Ici_zero_witness hR_pos⟩

/-- **Positive metric-line `[Nontrivial]` witness**: on $\mathbb{R}$ (a non-compact proper geodesic
$(R, D)$-thin space), `id` is a metric line with $0$-distance (hence $< D$) to every point. -/
theorem isMetricLine_real_witness {D : ℝ} (hD : 0 < D) :
    ∃ l : ℝ → ℝ, IsMetricLine l ∧ ∀ x : ℝ, Metric.infDist x (Set.range l) < D := by
  refine ⟨id, isMetricLine_iff.2 fun s t ↦ Real.dist_eq s t, fun x ↦ ?_⟩
  rw [Set.range_id, infDist_zero_of_mem (mem_univ x)]
  exact hD

end Witnesses

end Metric
