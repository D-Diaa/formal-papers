module

public import PaperLib.Probability.SkorokhodSpace.AldousModulus
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Aldous' Tightness Criterion and Continuity Loci on $D([0, T], \mathbb{R})$

Develops the relationship between continuous paths and the Skorokhod $J_1$ topology on general
compact intervals $[0, T]$ (`ProbabilityTheory.SkorokhodIcc T E`), transfers Aldous' stopping-time
tightness criterion from $\mathcal{D}[0, 1]$ (`AldousModulus`) to $D([0, T], \mathbb{R})$ for any
horizon $T > 0$, and provides non-vacuity and hypothesis-sharpness witnesses.

## Main declarations

- **Closedness of continuous paths and uniform closeness at continuous limits**:
  `ProbabilityTheory.SkorokhodIcc.range_ofContinuous`,
  `ProbabilityTheory.SkorokhodIcc.isClosed_setOf_continuous`,
  `ProbabilityTheory.SkorokhodIcc.isClosed_range_ofContinuous`,
  `ProbabilityTheory.SkorokhodIcc.eventually_forall_mem_uniformity_of_continuous`,
  `ProbabilityTheory.SkorokhodIcc.eventually_forall_dist_lt_of_continuous`,
  `ProbabilityTheory.SkorokhodIcc.eventually_forall_abs_sub_lt_of_continuous`,
  `ProbabilityTheory.SkorokhodIcc.tendsto_iff_tendstoUniformly_of_continuous`,
  `ProbabilityTheory.SkorokhodIcc.continuousAt_eval_of_continuous`.
- **Uniform supremum functional and Aldous tightness on $D([0, T], \mathbb{R})$ ($T > 0$)**:
  `ProbabilityTheory.SkorokhodIcc.supAbsFunctional`,
  `ProbabilityTheory.SkorokhodIcc.supAbsFunctional_def`,
  `ProbabilityTheory.SkorokhodIcc.supAbsFunctional_const`,
  `ProbabilityTheory.SkorokhodIcc.supAbsFunctional_zero`,
  `ProbabilityTheory.SkorokhodIcc.supAbsFunctional_neg`,
  `ProbabilityTheory.SkorokhodIcc.supAbsFunctional_nonneg`,
  `ProbabilityTheory.SkorokhodIcc.continuous_supAbsFunctional`,
  `ProbabilityTheory.SkorokhodIcc.abs_apply_le_supAbsFunctional`,
  `ProbabilityTheory.SkorokhodIcc.supAbsFunctional_le`,
  `ProbabilityTheory.isTightMeasureSet_skorokhodIcc_of_aldous_finite`,
  `ProbabilityTheory.isTightMeasureSet_skorokhodIcc_of_aldous`,
  `ProbabilityTheory.isTightMeasureSet_skorokhodIcc_of_aldous_natural`.
- **Non-vacuity and sharpness witnesses**:
  `ProbabilityTheory.exists_isTightMeasureSet_skorokhodIcc_aldous_lipschitz`,
  `ProbabilityTheory.not_isTightMeasureSet_skorokhodD01_moving_jump`,
  `ProbabilityTheory.not_isTightMeasureSet_skorokhodIcc_moving_jump`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity unitInterval

namespace ProbabilityTheory

/-! ### Part 1: Closedness of Continuous Paths and Uniform Closeness at Continuous Limits -/

namespace SkorokhodIcc

section ContinuousLocus

/-- The image of the canonical inclusion `ofContinuous : C([0, T], E) → SkorokhodIcc T E` is
precisely the subset of paths in `SkorokhodIcc T E` that are continuous on $[0, T]$. -/
public theorem range_ofContinuous {T : ℝ} {E : Type*} [TopologicalSpace E] :
    Set.range (ofContinuous : C(Icc (0 : ℝ) T, E) → SkorokhodIcc T E) =
      {x : SkorokhodIcc T E | Continuous ⇑x} := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨⟨⇑x, hx⟩, by ext t; rfl⟩⟩
  rintro ⟨f, rfl⟩
  exact f.continuous

/-- At any continuous path `x : SkorokhodIcc T E`, $J_1$-neighborhoods control uniform closeness on
all of $[0, T]$: for every entourage $W \in \mathcal{U}(E)$, eventually for $y$ near $x$ in the
Skorokhod $J_1$ topology we have $(x(t), y(t)) \in W$ simultaneously for all $t \in [0, T]$. -/
public theorem eventually_forall_mem_uniformity_of_continuous {T : ℝ} {E : Type*} [UniformSpace E]
    {x : SkorokhodIcc T E} (hx : Continuous ⇑x) {W : Set (E × E)} (hW : W ∈ 𝓤 E) :
    ∀ᶠ y in 𝓝 x, ∀ t : Icc (0 : ℝ) T, (x t, y t) ∈ W := by
  have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have huc : UniformContinuous ⇑x := CompactSpace.uniformContinuous_of_continuous hx
  rcases comp_symm_mem_uniformity_sets hW with ⟨U, hU, _, hUU⟩
  rcases Metric.mem_uniformity_dist.mp (Filter.mem_map.mp (huc hU)) with ⟨δ, hδ, hδ_uc⟩
  refine (nhds_hasBasis x).eventually_iff.mpr ⟨(δ, U), ⟨hδ, hU⟩, ?_⟩
  rintro y ⟨γ, hγt, hγU⟩ t
  have hdist : dist t (γ t) < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
    exact hγt t
  exact hUU ⟨x (γ t), hδ_uc hdist, hγU t⟩

/-- Metric form of uniform closeness at a continuous path `x : SkorokhodIcc T E`: for every
$\varepsilon > 0$, eventually for $y \in \mathcal{N}(x)$ we have $d(y(t), x(t)) < \varepsilon$ for
all $t \in [0, T]$. -/
public theorem eventually_forall_dist_lt_of_continuous {T : ℝ} {E : Type*} [PseudoMetricSpace E]
    {x : SkorokhodIcc T E} (hx : Continuous ⇑x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ t : Icc (0 : ℝ) T, dist (y t) (x t) < ε := by
  filter_upwards [eventually_forall_mem_uniformity_of_continuous hx
    (Metric.dist_mem_uniformity hε)] with y hy t
  rw [dist_comm]
  exact hy t

/-- Real-valued uniform closeness at a continuous path `x : SkorokhodIcc T ℝ`: for every
$\varepsilon > 0$, eventually for $y$ in the $J_1$-neighborhood filter `𝓝 x` we have
$|y(t) - x(t)| < \varepsilon$ for every $t \in [0, T]$. -/
public theorem eventually_forall_abs_sub_lt_of_continuous {T : ℝ}
    {x : SkorokhodIcc T ℝ} (hx : Continuous ⇑x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ t : Icc (0 : ℝ) T, |y t - x t| < ε := by
  simpa only [Real.dist_eq] using eventually_forall_dist_lt_of_continuous hx hε

/-- Convergence in the Skorokhod $J_1$ topology of `SkorokhodIcc T E` to a continuous limit path
`x` (`Continuous ⇑x`) is equivalent to uniform convergence on $[0, T]$. -/
public theorem tendsto_iff_tendstoUniformly_of_continuous {α : Type*} {l : Filter α}
    {T : ℝ} {E : Type*} [UniformSpace E] {F : α → SkorokhodIcc T E}
    {x : SkorokhodIcc T E} (hx : Continuous ⇑x) :
    Tendsto F l (𝓝 x) ↔ TendstoUniformly (fun a t ↦ F a t) ⇑x l := by
  rw [TendstoUniformly]
  constructor
  · intro hF W hW
    exact Filter.mem_map.mp (hF (eventually_forall_mem_uniformity_of_continuous hx hW))
  · intro hunif
    refine (nhds_hasBasis x).tendsto_right_iff.mpr fun q hq ↦ ?_
    filter_upwards [hunif q.2 hq.2] with a ha
    exact ⟨OrderIso.refl _, fun t ↦ by simpa using hq.1, fun t ↦ ha t⟩

/-- Pointwise evaluation `y ↦ y t` at any $t \in [0, T]$ is continuous at every path
`x : SkorokhodIcc T E` that is continuous on $[0, T]$ (`Continuous ⇑x`). -/
public theorem continuousAt_eval_of_continuous {T : ℝ} {E : Type*} [UniformSpace E]
    {x : SkorokhodIcc T E} (hx : Continuous ⇑x) (t : Icc (0 : ℝ) T) :
    ContinuousAt (fun y : SkorokhodIcc T E ↦ y t) x := by
  intro V hV
  rcases UniformSpace.mem_nhds_iff.mp hV with ⟨W, hW, hWV⟩
  rcases symm_of_uniformity hW with ⟨W', hW', hW'symm, hW'W⟩
  exact Filter.mem_map.mpr
    ((eventually_forall_mem_uniformity_of_continuous hx hW').mono fun y hy ↦
      hWV (SetRel.mem_ball.mpr (hW'W (hW'symm.symm _ _ (hy t)))))

/-- The set of continuous paths `{x : SkorokhodIcc T E | Continuous ⇑x}` is closed in the Skorokhod
$J_1$ topology on `SkorokhodIcc T E` for any uniform space $E$ and any $T \in \mathbb{R}$. -/
public theorem isClosed_setOf_continuous {T : ℝ} {E : Type*} [UniformSpace E] :
    IsClosed {x : SkorokhodIcc T E | Continuous ⇑x} := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  change Continuous ⇑x
  rw [continuous_iff_continuousAt]
  intro t₀ V hV
  rcases UniformSpace.mem_nhds_iff.mp hV with ⟨W, hW, hWV⟩
  rcases comp_symm_mem_uniformity_sets hW with ⟨W₂, hW₂, hW₂_symm, hW₂W⟩
  rcases comp_symm_mem_uniformity_sets hW₂ with ⟨W₁, hW₁, _, hW₁W₂⟩
  rcases comp_symm_mem_uniformity_sets hW₁ with ⟨U, hU, hU_symm, hUU⟩
  have hrc := Filter.mem_map.mp (x.isRightContinuous t₀ (SetRel.ball_mem_nhds (x t₀) hW₂))
  rcases Metric.mem_nhdsWithin_iff.mp hrc with ⟨δR, hδR, hδR_sub⟩
  refine Filter.mem_map.mpr ?_
  by_cases ht₀_pos : (0 : ℝ) < (t₀ : ℝ)
  · obtain ⟨l, hl⟩ := x.isCadlag.tendsto_nhdsLT t₀
    have hll := Filter.mem_map.mp (hl (SetRel.ball_mem_nhds l hU))
    rcases Metric.mem_nhdsWithin_iff.mp hll with ⟨δL, hδL, hδL_sub⟩
    have hxl : (x t₀, l) ∈ W₂ := by
      let δ₀ : ℝ := min δL (t₀ : ℝ)
      have hδ₀_pos : 0 < δ₀ := lt_min hδL ht₀_pos
      let ε : ℝ := δ₀ / 3
      have hε_def : ε = δ₀ / 3 := rfl
      have hε_pos : 0 < ε := by positivity
      rcases mem_closure_iff_nhds.mp hx _
        ((nhds_hasBasis x).mem_of_mem (i := (ε, U)) ⟨hε_pos, hU⟩) with
        ⟨y, ⟨γ, hγt, hγU⟩, hy_cont⟩
      dsimp only at hγt hγU
      let s₀ : Icc (0 : ℝ) T := γ.symm t₀
      have hγs₀ : γ s₀ = t₀ := γ.apply_symm_apply t₀
      have hs₀_close : |(t₀ : ℝ) - (s₀ : ℝ)| < ε := by simpa [hγs₀] using hγt s₀
      have hs₀_pos : 0 < (s₀ : ℝ) := by
        have habs := abs_lt.mp hs₀_close
        have : δ₀ ≤ (t₀ : ℝ) := min_le_right _ _
        linarith
      have hy_at := Filter.mem_map.mp
        (hy_cont.continuousAt (SetRel.ball_mem_nhds (y s₀) hU))
      rcases Metric.mem_nhds_iff.mp hy_at with ⟨δy, hδy, hδy_sub⟩
      let η : ℝ := min (δy / 2) (min (ε / 2) ((s₀ : ℝ) / 2))
      have hη_pos : 0 < η := lt_min (half_pos hδy) (lt_min (half_pos hε_pos) (half_pos hs₀_pos))
      let s_minus : Icc (0 : ℝ) T := ⟨(s₀ : ℝ) - η,
        by linarith [min_le_right (ε / 2) ((s₀ : ℝ) / 2),
          min_le_right (δy / 2) (min (ε / 2) ((s₀ : ℝ) / 2))],
        (sub_le_self _ hη_pos.le).trans s₀.2.2⟩
      have hs_lt_s₀ : s_minus < s₀ := show (s₀ : ℝ) - η < (s₀ : ℝ) by linarith
      have hγ_lt : γ s_minus < t₀ := hγs₀ ▸ γ.strictMono hs_lt_s₀
      have hs_in_ball : s_minus ∈ Metric.ball s₀ δy := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        change |((s₀ : ℝ) - η) - (s₀ : ℝ)| < δy
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδy)
      have hy_step : (y s₀, y s_minus) ∈ U :=
        hU_symm.symm _ _ (SetRel.mem_ball.mp (mem_preimage.mp (hδy_sub hs_in_ball)))
      have hγ_in_L : γ s_minus ∈ Metric.ball t₀ δL ∩ Iio t₀ := by
        refine ⟨?_, hγ_lt⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hlt_coe : (γ s_minus : ℝ) < (t₀ : ℝ) := hγ_lt
        rw [abs_of_neg (sub_neg.mpr hlt_coe), neg_sub]
        have habs_m := abs_lt.mp (hγt s_minus)
        have hs_coe : (s_minus : ℝ) = (s₀ : ℝ) - η := rfl
        have habs_0 := abs_lt.mp hs₀_close
        have hη_le : η ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hδ₀_le : δ₀ ≤ δL := min_le_left _ _
        linarith
      have hxl_step : (x (γ s_minus), l) ∈ U :=
        SetRel.mem_ball.mp (mem_preimage.mp (hδL_sub hγ_in_L))
      have hx_s0 : (x t₀, y s₀) ∈ U := by simpa only [hγs₀] using hγU s₀
      have hy_sm : (y s_minus, x (γ s_minus)) ∈ U := hU_symm.symm _ _ (hγU s_minus)
      exact hW₁W₂ ⟨y s_minus, hUU ⟨y s₀, hx_s0, hy_step⟩, hUU ⟨x (γ s_minus), hy_sm, hxl_step⟩⟩
    refine Metric.mem_nhds_iff.mpr ⟨min δR δL, lt_min hδR hδL, fun t ht ↦ hWV ?_⟩
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have htL : t ∈ Metric.ball t₀ δL ∩ Iio t₀ :=
        ⟨Metric.mem_ball.mp ht |>.trans_le (min_le_right _ _), hlt⟩
      have hlt_step : (x t, l) ∈ U :=
        SetRel.mem_ball.mp (mem_preimage.mp (hδL_sub htL))
      exact SetRel.mem_ball.mpr (hW₂W ⟨l,
        hW₁W₂ ⟨l, hUU ⟨x t, refl_mem_uniformity hU, hlt_step⟩, refl_mem_uniformity hW₁⟩,
        hW₂_symm.symm _ _ hxl⟩)
    · exact SetRel.mem_ball.mpr (refl_mem_uniformity hW)
    · have htR : t ∈ Metric.ball t₀ δR ∩ Ioi t₀ :=
        ⟨Metric.mem_ball.mp ht |>.trans_le (min_le_left _ _), hgt⟩
      have hgt_step : (x t, x t₀) ∈ W₂ :=
        SetRel.mem_ball.mp (mem_preimage.mp (hδR_sub htR))
      exact SetRel.mem_ball.mpr (hW₂W ⟨x t₀, hgt_step, refl_mem_uniformity hW₂⟩)
  · refine Metric.mem_nhds_iff.mpr ⟨δR, hδR, fun t ht ↦ hWV ?_⟩
    have ht₀_eq : (t₀ : ℝ) = 0 := le_antisymm (not_lt.mp ht₀_pos) t₀.2.1
    rcases eq_or_lt_of_le (show (t₀ : ℝ) ≤ (t : ℝ) by linarith [t.2.1]) with heq | hgt
    · have hteq : t = t₀ := Subtype.ext heq.symm
      rw [hteq]
      exact SetRel.mem_ball.mpr (refl_mem_uniformity hW)
    · have htR : t ∈ Metric.ball t₀ δR ∩ Ioi t₀ := ⟨ht, hgt⟩
      have hgt_step : (x t, x t₀) ∈ W₂ :=
        SetRel.mem_ball.mp (mem_preimage.mp (hδR_sub htR))
      exact SetRel.mem_ball.mpr (hW₂W ⟨x t₀, hgt_step, refl_mem_uniformity hW₂⟩)

/-- The range of `SkorokhodIcc.ofContinuous : C([0, T], E) → SkorokhodIcc T E` is closed in the
Skorokhod $J_1$ topology on `SkorokhodIcc T E` for any uniform space $E$ and any
$T \in \mathbb{R}$. -/
public theorem isClosed_range_ofContinuous {T : ℝ} {E : Type*} [UniformSpace E] :
    IsClosed (Set.range (ofContinuous : C(Icc (0 : ℝ) T, E) → SkorokhodIcc T E)) := by
  rw [range_ofContinuous]
  exact isClosed_setOf_continuous

end ContinuousLocus

end SkorokhodIcc

/-! ### Part 2: Aldous' Tightness Criterion on $D([0, T], \mathbb{R})$ ($T > 0$) -/

section AldousIcc

namespace SkorokhodIcc

/-- Uniform supremum norm functional $\sup_{t \in [0, T]} |x(t)|$ on `SkorokhodIcc T ℝ` for
$T > 0$ (transferred continuously along `skorokhodIccEquivD01 hT`). -/
noncomputable def supAbsFunctional {T : ℝ} (hT : 0 < T) (x : SkorokhodIcc T ℝ) : ℝ :=
  ProbabilityTheory.supAbsFunctional (skorokhodIccEquivD01 hT x)

lemma supAbsFunctional_def {T : ℝ} (hT : 0 < T) (x : SkorokhodIcc T ℝ) :
    supAbsFunctional hT x = ProbabilityTheory.supAbsFunctional (skorokhodIccEquivD01 hT x) := rfl

/-- Continuous dependence of `SkorokhodIcc.supAbsFunctional` on the Skorokhod $J_1$ topology. -/
@[continuity, fun_prop]
lemma continuous_supAbsFunctional {T : ℝ} (hT : 0 < T) :
    Continuous (supAbsFunctional hT) :=
  ProbabilityTheory.continuous_supAbsFunctional.comp (skorokhodIccEquivD01 hT).continuous

/-- Pointwise bound $|x(t)| \le \sup_{s \in [0, T]} |x(s)|$ for `x : SkorokhodIcc T ℝ`. -/
lemma abs_apply_le_supAbsFunctional {T : ℝ} (hT : 0 < T) (x : SkorokhodIcc T ℝ)
    (t : Icc (0 : ℝ) T) : |x t| ≤ supAbsFunctional hT x := by
  simpa [supAbsFunctional_def, skorokhodIccEquivD01_apply] using
    ProbabilityTheory.abs_apply_le_supAbsFunctional (skorokhodIccEquivD01 hT x)
      ((iccZeroOneOrderIso T hT).symm t)

/-- Least-upper-bound characterization of `SkorokhodIcc.supAbsFunctional`. -/
lemma supAbsFunctional_le {T : ℝ} (hT : 0 < T) {x : SkorokhodIcc T ℝ} {c : ℝ}
    (hc : ∀ t : Icc (0 : ℝ) T, |x t| ≤ c) : supAbsFunctional hT x ≤ c :=
  ProbabilityTheory.supAbsFunctional_le fun u ↦ hc (iccZeroOneOrderIso T hT u)

/-- Nonnegativity of `SkorokhodIcc.supAbsFunctional`. -/
lemma supAbsFunctional_nonneg {T : ℝ} (hT : 0 < T) (x : SkorokhodIcc T ℝ) :
    0 ≤ supAbsFunctional hT x :=
  (abs_nonneg (x ⟨0, le_rfl, hT.le⟩)).trans
    (abs_apply_le_supAbsFunctional hT x ⟨0, le_rfl, hT.le⟩)

/-- Uniform supremum norm of a constant path `SkorokhodIcc.const c` equals `|c|`. -/
@[simp, grind =]
lemma supAbsFunctional_const {T : ℝ} (hT : 0 < T) (c : ℝ) :
    supAbsFunctional hT (SkorokhodIcc.const c) = |c| :=
  le_antisymm (supAbsFunctional_le hT fun _ ↦ le_rfl)
    (abs_apply_le_supAbsFunctional hT (SkorokhodIcc.const c) ⟨0, le_rfl, hT.le⟩)

/-- Uniform supremum norm of the zero path in `SkorokhodIcc T ℝ` is `0`. -/
@[simp, grind =]
lemma supAbsFunctional_zero {T : ℝ} (hT : 0 < T) :
    supAbsFunctional hT 0 = 0 :=
  le_antisymm (supAbsFunctional_le hT fun _ ↦ by simp) (supAbsFunctional_nonneg hT 0)

/-- Negation invariance of `SkorokhodIcc.supAbsFunctional`. -/
@[simp, grind =]
lemma supAbsFunctional_neg {T : ℝ} (hT : 0 < T) (x : SkorokhodIcc T ℝ) :
    supAbsFunctional hT (-x) = supAbsFunctional hT x :=
  le_antisymm
    (supAbsFunctional_le hT fun t ↦ by simpa using abs_apply_le_supAbsFunctional hT x t)
    (supAbsFunctional_le hT fun t ↦ by
      have h := abs_apply_le_supAbsFunctional hT (-x) t
      simpa using h)

end SkorokhodIcc

/-- **Aldous' tightness criterion on $D([0, T], \mathbb{R})$ ($T > 0$, finite-range stopping-time
version)**: transferred via the linear rescaling homeomorphism `skorokhodIccEquivD01 hT`. -/
theorem isTightMeasureSet_skorokhodIcc_of_aldous_finite
    {T : ℝ} (hT : 0 < T)
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : (i : ι) → Filtration (Icc (0 : ℝ) T) inferInstance}
    {X : (i : ι) → Ω i → SkorokhodIcc T ℝ}
    (hX : ∀ i, Measurable (X i))
    (hX_adapt : ∀ i (t : Icc (0 : ℝ) T), Measurable[ℱ i t] (fun ω ↦ X i ω t))
    (hsup : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ i, P i {ω | M < SkorokhodIcc.supAbsFunctional hT (X i ω)} ≤ η)
    (hald : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ i (τ : Ω i → Icc (0 : ℝ) T), IsFiniteStoppingTimeOn (ℱ i) τ →
        ∀ (θ : ℝ) (hθ : 0 ≤ θ), θ ≤ δ →
        (P i).real {ω | ε ≤ |X i ω ⟨min T ((τ ω : ℝ) + θ),
          le_min hT.le (add_nonneg (τ ω).2.1 hθ), min_le_left _ _⟩ - X i ω (τ ω)|} ≤ η) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) := by
  let e := skorokhodIccEquivD01 hT
  let Y : (i : ι) → Ω i → SkorokhodD01 := fun i ω ↦ e (X i ω)
  have hY : ∀ i, Measurable (Y i) := fun i ↦ e.continuous.measurable.comp (hX i)
  let 𝒢 : (i : ι) → Filtration I inferInstance := fun i ↦
    { seq := fun u ↦ ℱ i (iccZeroOneOrderIso T hT u)
      mono' := fun _ _ huv ↦ (ℱ i).mono ((iccZeroOneOrderIso T hT).monotone huv)
      le' := fun u ↦ (ℱ i).le (iccZeroOneOrderIso T hT u) }
  have hY_adapt : ∀ i (u : I), Measurable[𝒢 i u] (fun ω ↦ Y i ω u) := fun i u ↦ by
    simpa [Y, e, skorokhodIccEquivD01_apply] using hX_adapt i (iccZeroOneOrderIso T hT u)
  have hsupY : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ i, P i {ω | M < supAbsFunctional (Y i ω)} ≤ η := fun η hη ↦ by
    simpa [Y, e, SkorokhodIcc.supAbsFunctional_def] using hsup η hη
  have haldY : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ i (τ : Ω i → I), IsFiniteStoppingTimeOn (𝒢 i) τ →
        ∀ (θ : ℝ) (hθ : 0 ≤ θ), θ ≤ δ →
        (P i).real {ω | ε ≤ |Y i ω ⟨min 1 ((τ ω : ℝ) + θ),
          le_min zero_le_one (add_nonneg (τ ω).2.1 hθ), min_le_left _ _⟩ - Y i ω (τ ω)|} ≤ η := by
    intro ε hε η hη
    rcases hald ε hε η hη with ⟨δ, hδ, hδ_le⟩
    refine ⟨δ / T, div_pos hδ hT, fun i τ hτ θ hθ0 hθle ↦ ?_⟩
    let τT : Ω i → Icc (0 : ℝ) T := fun ω ↦ iccZeroOneOrderIso T hT (τ ω)
    have hτT : IsFiniteStoppingTimeOn (ℱ i) τT := by
      refine ⟨(hτ.finite_range.image (iccZeroOneOrderIso T hT)).subset ?_,
        isStoppingTime_coe fun t ↦ ?_⟩
      · rintro _ ⟨ω, rfl⟩; exact ⟨τ ω, ⟨ω, rfl⟩, rfl⟩
      have heq : {ω : Ω i | τT ω ≤ t} = {ω : Ω i | τ ω ≤ (iccZeroOneOrderIso T hT).symm t} := by
        ext ω; simp only [mem_ofPred_eq, τT, OrderIso.le_symm_apply]
      rw [heq]
      have h1 := hτ.measurableSet_le ((iccZeroOneOrderIso T hT).symm t)
      change MeasurableSet[(ℱ i) (iccZeroOneOrderIso T hT ((iccZeroOneOrderIso T hT).symm t))]
        {ω : Ω i | τ ω ≤ (iccZeroOneOrderIso T hT).symm t} at h1
      rwa [(iccZeroOneOrderIso T hT).apply_symm_apply] at h1
    have hθT_nn : 0 ≤ θ * T := mul_nonneg hθ0 hT.le
    have hθT_le : θ * T ≤ δ :=
      (mul_le_mul_of_nonneg_right hθle hT.le).trans_eq (div_mul_cancel₀ δ hT.ne')
    have hmin_eq : ∀ ω, iccZeroOneOrderIso T hT ⟨min 1 ((τ ω : ℝ) + θ),
        le_min zero_le_one (add_nonneg (τ ω).2.1 hθ0), min_le_left _ _⟩ =
        ⟨min T ((τT ω : ℝ) + θ * T), le_min hT.le (add_nonneg (τT ω).2.1 hθT_nn),
          min_le_left _ _⟩ := fun ω ↦ by
      ext1; change min 1 ((τ ω : ℝ) + θ) * T = min T ((τ ω : ℝ) * T + θ * T)
      rw [min_mul_of_nonneg _ _ hT.le, one_mul, add_mul]
    have hset_eq : {ω : Ω i | ε ≤ |Y i ω ⟨min 1 ((τ ω : ℝ) + θ),
        le_min zero_le_one (add_nonneg (τ ω).2.1 hθ0), min_le_left _ _⟩ - Y i ω (τ ω)|} =
        {ω : Ω i | ε ≤ |X i ω ⟨min T ((τT ω : ℝ) + θ * T),
          le_min hT.le (add_nonneg (τT ω).2.1 hθT_nn), min_le_left _ _⟩ - X i ω (τT ω)|} := by
      ext ω
      simp only [mem_ofPred_eq, Y, e, skorokhodIccEquivD01_apply, hmin_eq ω, τT]
    rw [hset_eq]
    exact hδ_le i τT hτT (θ * T) hθT_nn hθT_le
  have htightY : IsTightMeasureSet (Set.range fun i ↦ (P i).map (Y i)) :=
    isTightMeasureSet_skorokhodD01_of_aldous_finite hY hY_adapt hsupY haldY
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htightY ⊢
  intro ε hε
  obtain ⟨K, hK_comp, hK_le⟩ := htightY ε hε
  refine ⟨e.symm '' K, hK_comp.image e.symm.continuous, ?_⟩
  rintro _ ⟨i, rfl⟩
  have he_pre : e.symm '' K = e ⁻¹' K := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩⟩
  have hmeas_c : MeasurableSet (e.symm '' K)ᶜ := by
    rw [he_pre]
    exact (e.continuous.measurable hK_comp.measurableSet).compl
  rw [Measure.map_apply (hX i) hmeas_c]
  have heq_set : X i ⁻¹' (e.symm '' K)ᶜ = Y i ⁻¹' Kᶜ := by
    ext ω; simp [Y, he_pre]
  rw [heq_set, ← Measure.map_apply (hY i) hK_comp.measurableSet.compl]
  exact hK_le _ ⟨i, rfl⟩

/-- **Aldous' tightness criterion on $D([0, T], \mathbb{R})$ ($T > 0$, general stopping-time
version)**. -/
theorem isTightMeasureSet_skorokhodIcc_of_aldous
    {T : ℝ} (hT : 0 < T)
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : (i : ι) → Filtration (Icc (0 : ℝ) T) inferInstance}
    {X : (i : ι) → Ω i → SkorokhodIcc T ℝ}
    (hX : ∀ i, Measurable (X i))
    (hX_adapt : ∀ i (t : Icc (0 : ℝ) T), Measurable[ℱ i t] (fun ω ↦ X i ω t))
    (hsup : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ i, P i {ω | M < SkorokhodIcc.supAbsFunctional hT (X i ω)} ≤ η)
    (hald : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ i (τ : Ω i → Icc (0 : ℝ) T),
        IsStoppingTime (ℱ i) (fun ω ↦ (τ ω : WithTop (Icc (0 : ℝ) T))) →
        ∀ (θ : ℝ) (hθ : 0 ≤ θ), θ ≤ δ →
        (P i).real {ω | ε ≤ |X i ω ⟨min T ((τ ω : ℝ) + θ),
          le_min hT.le (add_nonneg (τ ω).2.1 hθ), min_le_left _ _⟩ - X i ω (τ ω)|} ≤ η) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) :=
  isTightMeasureSet_skorokhodIcc_of_aldous_finite hT hX hX_adapt hsup
    fun ε hε η hη ↦ let ⟨δ, hδ, h⟩ := hald ε hε η hη
      ⟨δ, hδ, fun i τ hτ θ hθ0 hθle ↦ h i τ hτ.isStoppingTime θ hθ0 hθle⟩

/-- **Aldous' tightness criterion on $D([0, T], \mathbb{R})$ ($T > 0$, natural-filtration
version)**. -/
theorem isTightMeasureSet_skorokhodIcc_of_aldous_natural
    {T : ℝ} (hT : 0 < T)
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : (i : ι) → Ω i → SkorokhodIcc T ℝ}
    (hX : ∀ i, Measurable (X i))
    (hsup : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ i, P i {ω | M < SkorokhodIcc.supAbsFunctional hT (X i ω)} ≤ η)
    (hald : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ i (τ : Ω i → Icc (0 : ℝ) T),
        IsFiniteStoppingTimeOn (naturalFiltrationIcc (X i) (hX i)) τ →
        ∀ (θ : ℝ) (hθ : 0 ≤ θ), θ ≤ δ →
        (P i).real {ω | ε ≤ |X i ω ⟨min T ((τ ω : ℝ) + θ),
          le_min hT.le (add_nonneg (τ ω).2.1 hθ), min_le_left _ _⟩ - X i ω (τ ω)|} ≤ η) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) :=
  isTightMeasureSet_skorokhodIcc_of_aldous_finite hT hX
    (fun i t ↦ adapted_naturalFiltrationIcc (X i) (hX i) t) hsup hald

end AldousIcc

/-! ### Part 3: Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma ite_eq_left {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private lemma ite_eq_right {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

/-- **Non-vacuity witness on $D([0, T], \mathbb{R})$ ($T > 0$)**: the deterministic uniformly
Lipschitz family $X_n(t) = (n / (n + 1)) (t / T)$ satisfies the Aldous tightness hypotheses and
induces a tight family of laws in `SkorokhodIcc T ℝ`. -/
theorem exists_isTightMeasureSet_skorokhodIcc_aldous_lipschitz {T : ℝ} (hT : 0 < T) :
    ∃ (X : ℕ → Unit → SkorokhodIcc T ℝ),
      (∀ n, Measurable (X n)) ∧
      IsTightMeasureSet (Set.range fun n ↦ (Measure.dirac ()).map (X n)) := by
  let f : ℕ → Icc (0 : ℝ) T → ℝ := fun n t ↦ ((n : ℝ) / ((n : ℝ) + 1)) * ((t : ℝ) / T)
  have hf_cont : ∀ n, Continuous (f n) := fun n ↦
    continuous_const.mul (continuous_subtype_val.div_const T)
  let X : ℕ → Unit → SkorokhodIcc T ℝ := fun n _ ↦ SkorokhodIcc.ofContinuous ⟨f n, hf_cont n⟩
  refine ⟨X, fun _ ↦ measurable_const, isTightMeasureSet_skorokhodIcc_of_aldous_natural hT
    (fun _ ↦ measurable_const) (fun _ _ ↦ ⟨1, zero_le_one, fun n ↦ ?_⟩)
    (fun ε hε _ _ ↦ ⟨(ε / 2) * T, mul_pos (half_pos hε) hT, fun n τ _ θ hθ0 hθle ↦ ?_⟩)⟩
  · have hle1 : SkorokhodIcc.supAbsFunctional hT (X n ()) ≤ 1 := by
      refine SkorokhodIcc.supAbsFunctional_le hT fun t ↦ ?_
      change |((n : ℝ) / ((n : ℝ) + 1)) * ((t : ℝ) / T)| ≤ 1
      have h1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have h2 : (t : ℝ) / T ≤ 1 := (div_le_one hT).mpr t.2.2
      have hnn : 0 ≤ ((n : ℝ) / ((n : ℝ) + 1)) * ((t : ℝ) / T) :=
        mul_nonneg (by positivity) (div_nonneg t.2.1 hT.le)
      rw [abs_of_nonneg hnn]
      exact (mul_le_mul h1 h2 (div_nonneg t.2.1 hT.le) zero_le_one).trans_eq (one_mul 1)
    have hempty : {ω : Unit | 1 < SkorokhodIcc.supAbsFunctional hT (X n ω)} = ∅ := by
      ext ⟨⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact hle1
    simp [hempty]
  · simp only [Measure.real_def]
    have hdiff : ∀ ω : Unit, |X n ω ⟨min T ((τ ω : ℝ) + θ),
        le_min hT.le (add_nonneg (τ ω).2.1 hθ0), min_le_left _ _⟩ - X n ω (τ ω)| ≤ ε / 2 :=
      fun ω ↦ by
        change |((n : ℝ) / ((n : ℝ) + 1)) * (min T ((τ ω : ℝ) + θ) / T) -
            ((n : ℝ) / ((n : ℝ) + 1)) * ((τ ω : ℝ) / T)| ≤ ε / 2
        rw [← mul_sub, ← sub_div, abs_mul, abs_of_nonneg (by positivity)]
        have h1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have hsub_nn : 0 ≤ min T ((τ ω : ℝ) + θ) - (τ ω : ℝ) :=
          sub_nonneg.mpr (le_min (τ ω).2.2 (by linarith))
        have hsub_le : min T ((τ ω : ℝ) + θ) - (τ ω : ℝ) ≤ θ := by
          linarith [min_le_right T ((τ ω : ℝ) + θ)]
        have hdiv : |min T ((τ ω : ℝ) + θ) - (τ ω : ℝ)| / T ≤ ε / 2 := by
          rw [abs_of_nonneg hsub_nn, div_le_iff₀ hT]
          exact hsub_le.trans hθle
        rw [abs_div, abs_of_pos hT]
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by simpa using hdiv)
    have hempty : {ω : Unit | ε ≤ |X n ω ⟨min T ((τ ω : ℝ) + θ),
        le_min hT.le (add_nonneg (τ ω).2.1 hθ0), min_le_left _ _⟩ - X n ω (τ ω)|} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact (hdiff ω).trans_lt (half_lt_self hε)
    rw [hempty, measure_empty, ENNReal.toReal_zero]; positivity

/-- **Hypothesis-sharpness counterexample on $\mathcal{D}[0, 1]$**: the deterministic moving
step functions $f_n = \mathbf{1}_{[1/(n+2), 1]}$ are uniformly bounded by $1$ and satisfy
`f_n(t + θ) - f_n(t) = 0` for every *fixed* $t$ and sufficiently large $n$ (failing Aldous'
*stopping-time* condition at $\tau_n = 1/(n+2) - \theta/2$), and their laws are **not** tight in
`SkorokhodD01`. -/
theorem not_isTightMeasureSet_skorokhodD01_moving_jump :
    ∃ f : ℕ → SkorokhodD01,
      (∀ n, supAbsFunctional (f n) ≤ 1) ∧
      (∀ t : I, t ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, ContinuousAt (f n : I → ℝ) t) ∧
      ¬ IsTightMeasureSet (Set.range fun n ↦ (Measure.dirac ()).map (fun _ ↦ f n)) := by
  let g : ℕ → I → ℝ := fun n t ↦ if 1 / ((n : ℝ) + 2) ≤ (t : ℝ) then 1 else 0
  have hg_cadlag : ∀ n, IsCadlag (g n) := fun n ↦ by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · change Tendsto (g n) (𝓝[>] t) (𝓝 (g n t))
      dsimp only [g]
      by_cases ht : 1 / ((n : ℝ) + 2) ≤ (t : ℝ)
      · simp only [ht, ↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [ite_eq_left (ht.trans (show (t : ℝ) < (s : ℝ) from hs).le)]
      · simp only [ht, ↓reduceIte]
        have hopen : IsOpen {s : I | (s : ℝ) < 1 / ((n : ℝ) + 2)} :=
          isOpen_lt continuous_subtype_val continuous_const
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (not_le.mp ht))] with s hs
        rw [ite_eq_right (not_le_of_gt hs)]
    · by_cases ht : 1 / ((n : ℝ) + 2) < (t : ℝ)
      · have hopen : IsOpen {s : I | 1 / ((n : ℝ) + 2) < (s : ℝ)} :=
          isOpen_lt continuous_const continuous_subtype_val
        refine ⟨1, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht)] with s hs
        dsimp only [g]; rw [ite_eq_left hs.le]
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        dsimp only [g]
        rw [ite_eq_right (not_le_of_gt
          ((show (s : ℝ) < (t : ℝ) from hs).trans_le (not_lt.mp ht)))]
  let f : ℕ → SkorokhodD01 := fun n ↦ ⟨g n, (isCadlagOnIcc_iff_isCadlag _).mpr (hg_cadlag n)⟩
  refine ⟨f, fun n ↦ supAbsFunctional_le fun t ↦ by
      change |g n t| ≤ 1; dsimp only [g]; split_ifs <;> norm_num,
    fun t ht0 ↦ ?_, fun htight ↦ ?_⟩
  · have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm))
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : 1 / ((n : ℝ) + 2) < (t : ℝ) := by
      have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (by omega : N + 1 ≤ n + 2)
      exact h1.trans_lt hN
    have hopen : IsOpen {s : I | 1 / ((n : ℝ) + 2) < (s : ℝ)} :=
      isOpen_lt continuous_const continuous_subtype_val
    refine ContinuousWithinAt.continuousAt ?_ (hopen.mem_nhds hlt)
    exact continuousOn_const.congr (fun s hs ↦ by
      change g n s = 1; dsimp only [g]
      rw [ite_eq_left (le_of_lt hs)]) |>.continuousWithinAt hlt
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
    obtain ⟨K, hK_comp, hK_le⟩ := htight (1 / 2) (by norm_num)
    have hf_in_K : ∀ n, f n ∈ K := fun n ↦ by
      by_contra hnot
      have hμ := hK_le (Measure.dirac (f n)) ⟨n, by simp⟩
      simp only [Measure.dirac_apply' _ hK_comp.measurableSet.compl,
        Set.indicator_of_mem (mem_compl hnot), Pi.one_apply] at hμ
      norm_num at hμ
    obtain ⟨fstar, _, φ, hφ_mono, hφ_tend⟩ := isCompact_iff_isSeqCompact.mp hK_comp hf_in_K
    have hfstar0 : |fstar 0| ≤ 1 / 4 := by
      obtain ⟨k₀, hk₀_all⟩ := Metric.tendsto_atTop.mp hφ_tend (1 / 4) (by norm_num)
      have hk₀ := hk₀_all k₀ le_rfl
      rw [SkorokhodD01.dist_eq] at hk₀
      rcases exists_timeChange01_skorokhodJ1Cost_lt hk₀ with ⟨lam, hlam⟩
      have h0 := (abs_apply_sub_le_skorokhodJ1Cost (f (φ k₀)) fstar lam 0).trans_lt hlam
      have hf0 : f (φ k₀) (lam 0) = 0 := by
        rw [lam.map_zero]
        change g (φ k₀) 0 = 0
        dsimp only [g]
        exact ite_eq_right (not_le_of_gt (by positivity))
      rw [hf0, zero_sub, abs_neg] at h0
      exact h0.le
    rcases Metric.tendsto_nhdsWithin_nhds.mp
      (fstar.isCadlag.tendsto_nhdsGT (show (0 : I) < 1 from zero_lt_one)) (1 / 4) (by norm_num)
      with ⟨δ, hδ, hδ_lt⟩
    have hfstar_small : ∀ s : I, (s : ℝ) < δ → |fstar s| ≤ 1 / 2 := fun s hs ↦ by
      rcases eq_or_lt_of_le s.2.1 with hs0 | hs_pos
      · rw [show s = 0 from Subtype.ext hs0.symm]; linarith
      · have hdist_s : dist s (0 : I) < δ := by
          rw [Subtype.dist_eq, Real.dist_eq]; simpa [abs_of_pos hs_pos] using hs
        have hlt := hδ_lt (show (0 : I) < s from hs_pos) hdist_s
        rw [Real.dist_eq] at hlt
        rw [abs_le]
        constructor <;> linarith [abs_lt.mp hlt, abs_le.mp hfstar0]
    let η : ℝ := min (δ / 2) (1 / 4)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hφ_tend η hη_pos
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hδ)
    let k : ℕ := max N₁ N₂
    have hdist_k : dist (f (φ k)) fstar < η := hN₁ k (le_max_left _ _)
    rw [SkorokhodD01.dist_eq] at hdist_k
    rcases exists_timeChange01_skorokhodJ1Cost_lt hdist_k with ⟨lam, hlam⟩
    have hjump_lt : 1 / ((φ k : ℝ) + 2) < δ / 2 := by
      have hk_ge : N₂ ≤ φ k := (le_max_right N₁ N₂).trans (hφ_mono.id_le k)
      have h1 : (1 : ℝ) / ((φ k : ℝ) + 2) ≤ 1 / ((N₂ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N₂ + 1 ≤ φ k + 2))
      exact h1.trans_lt hN₂
    let u_jump : I := ⟨1 / ((φ k : ℝ) + 2), by positivity,
      (div_le_one (by positivity)).mpr (by linarith)⟩
    let tk : I := lam⁻¹ u_jump
    have hlam_tk : lam tk = u_jump := lam.apply_inv_apply u_jump
    have htk_close : |(tk : ℝ) - (u_jump : ℝ)| < η :=
      ((abs_sub_le_timeChangeDist lam⁻¹ u_jump).trans_eq (timeChangeDist_inv lam)).trans_lt
        ((timeChangeDist_le_skorokhodJ1Cost (f (φ k)) fstar lam).trans_lt hlam)
    have htk_lt_δ : (tk : ℝ) < δ := by
      have habs := abs_lt.mp htk_close
      have hu_coe : (u_jump : ℝ) = 1 / ((φ k : ℝ) + 2) := rfl
      have hη_le : η ≤ δ / 2 := min_le_left _ _
      linarith
    have hfstar_tk : |fstar tk| ≤ 1 / 2 := hfstar_small tk htk_lt_δ
    have hcost_tk : |f (φ k) (lam tk) - fstar tk| < η :=
      (abs_apply_sub_le_skorokhodJ1Cost (f (φ k)) fstar lam tk).trans_lt hlam
    have hfk_one : f (φ k) (lam tk) = 1 := by
      rw [hlam_tk]
      change g (φ k) u_jump = 1
      dsimp only [g, u_jump]
      exact ite_eq_left le_rfl
    rw [hfk_one] at hcost_tk
    have hη_q : η ≤ 1 / 4 := min_le_right _ _
    linarith [abs_lt.mp hcost_tk, abs_le.mp hfstar_tk]

/-- **Hypothesis-sharpness counterexample on $D([0, T], \mathbb{R})$ ($T > 0$)**: the moving
step functions $x_n = \mathbf{1}_{[T/(n+2), T]}$ are uniformly bounded by $1$ and eventually
continuous at every $t \in (0, T]$, yet fail tightness in `SkorokhodIcc T ℝ`. -/
theorem not_isTightMeasureSet_skorokhodIcc_moving_jump {T : ℝ} (hT : 0 < T) :
    ∃ x : ℕ → SkorokhodIcc T ℝ,
      (∀ n, SkorokhodIcc.supAbsFunctional hT (x n) ≤ 1) ∧
      ¬ IsTightMeasureSet (Set.range fun n ↦ (Measure.dirac ()).map (fun _ ↦ x n)) := by
  rcases not_isTightMeasureSet_skorokhodD01_moving_jump with ⟨f, hf_bdd, _, hf_not⟩
  let e := skorokhodIccEquivD01 hT
  refine ⟨fun n ↦ e.symm (f n), fun n ↦ by
    simpa [SkorokhodIcc.supAbsFunctional_def, e] using hf_bdd n, fun htight ↦ ?_⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  apply hf_not
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK_comp, hK_le⟩ := htight ε hε
  have hKe_meas : MeasurableSet (e '' K) := (hK_comp.image e.continuous).measurableSet
  have hK_meas : MeasurableSet K := by
    have hpre : e ⁻¹' (e '' K) = K := Set.preimage_image_eq K e.injective
    rw [← hpre]
    exact e.continuous.measurable hKe_meas
  refine ⟨e '' K, hK_comp.image e.continuous, ?_⟩
  rintro _ ⟨n, rfl⟩
  have he_pre : e '' K = e.symm ⁻¹' K := by
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  rw [Measure.map_apply measurable_const hKe_meas.compl]
  have hpre_eq : (fun _ : Unit ↦ f n) ⁻¹' (e '' K)ᶜ = (fun _ : Unit ↦ e.symm (f n)) ⁻¹' Kᶜ := by
    ext ⟨⟩; simp [he_pre]
  rw [hpre_eq, ← Measure.map_apply measurable_const hK_meas.compl]
  exact hK_le _ ⟨n, rfl⟩

end Witnesses

end ProbabilityTheory
