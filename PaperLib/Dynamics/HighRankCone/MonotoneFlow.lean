module

public import PaperLib.Dynamics.HighRankCone.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Regularity, Openness, Borel Measurability, and Collinearity for Cone-Monotone Flows

This module develops the analytical, topological, and Borel-measurability properties of smooth
flows monotone with respect to Fusco–Oliva cones of rank $k$:

- $C^2$ flows are $C^{1,\alpha}$-smooth for every $\alpha \in (0, 1]$, and in particular
  $C^{1,1}$-smooth (`Dynamics.isC1AlphaFlow_of_contDiff_two`,
  `Dynamics.isC1AlphaFlow_one_of_contDiff_two`);
- strong cone monotonicity implies cone monotonicity when $0 \in C$
  (`Dynamics.IsStronglyConeMonotone.isConeMonotone`,
  `Dynamics.IsKCone.isConeMonotone_of_isStronglyConeMonotone`), and under cone monotonicity the
  pseudo-ordered locus $Q_C(\Phi)$ admits a two-sided real-time characterization
  (`Dynamics.mem_pseudoOrderedSet_iff_exists_real`) and is $\Phi$-invariant
  (`Dynamics.apply_mem_pseudoOrderedSet_iff`, `Dynamics.isInvariant_pseudoOrderedSet`);
- under strong cone monotonicity, $Q_C(\Phi)$ is open (`Dynamics.isOpen_pseudoOrderedSet`), Borel
  measurable (`Dynamics.measurableSet_pseudoOrderedSet`), and inherited from $\omega$-limit points
  (`Dynamics.mem_pseudoOrderedSet_of_mem_omegaLimitPt`), and any point with nonzero initial
  velocity in $\mathrm{int}(C)$ lies in $Q_C(\Phi)$
  (`Dynamics.mem_pseudoOrderedSet_of_hasDerivAt_mem_interior`);
- on every separable proper metric space with an opens-measurable structure (and in particular on
  $\mathbb{R}^n$), the singleton-$\omega$-limit locus $S(\Phi)$ of any continuous flow is Borel
  measurable (`Dynamics.measurableSet_singletonOmegaSet_of_proper`,
  `Dynamics.measurableSet_singletonOmegaSet`), and for bounded forward orbits membership in
  $S(\Phi)$ is equivalent to convergence to an equilibrium
  (`Dynamics.mem_singletonOmegaSet_iff_exists_stationaryPt_tendsto`,
  `Dynamics.not_mem_singletonOmegaSet_of_disjoint_stationarySet`);
- the Hirsch–Sanchez–Feng–Wang–Wu collinearity lemma
  (`Dynamics.mem_pseudoOrderedSet_or_stationarySet_of_tendsto`), showing that any common sequential
  limit $z$ of distinct cone-ordered trajectories under a strongly cone-monotone flow belongs to
  $Q_C(\Phi) \cup \mathcal{E}(\Phi)$;
- a concrete diagonal linear flow on $\mathbb{R}^3$ (`Dynamics.rankTwoLinearConeFlow`) satisfying
  `Dynamics.SatisfiesHighRankConeHyp` for the $2$-solid quadratic cone
  $C^-(\mathrm{diag}(-1, -1, 1))$ with nonempty `pseudoOrderedSet` and `singletonOmegaSet`.

## Main declarations

- `Dynamics.IsC1AlphaFlow.mono_exponent`, `Dynamics.isC1AlphaFlow_of_contDiff_two`,
  `Dynamics.isC1AlphaFlow_one_of_contDiff_two`: Hölder-exponent monotonicity and $C^2 \implies
  C^{1,1}$ regularity for continuous flows.
- `Dynamics.IsStronglyConeMonotone.isConeMonotone`,
  `Dynamics.IsKCone.isConeMonotone_of_isStronglyConeMonotone`,
  `Dynamics.mem_pseudoOrderedSet_iff_exists_real`, `Dynamics.apply_mem_pseudoOrderedSet_iff`,
  `Dynamics.isInvariant_pseudoOrderedSet`: cone monotonicity and two-sided invariance of
  `Dynamics.pseudoOrderedSet`.
- `Dynamics.isOpen_pseudoOrderedSet`, `Dynamics.measurableSet_pseudoOrderedSet`,
  `Dynamics.mem_pseudoOrderedSet_of_mem_omegaLimitPt`,
  `Dynamics.mem_pseudoOrderedSet_of_hasDerivAt_mem_interior`: openness, measurability,
  $\omega$-limit inheritance, and initial-velocity criterion for `Dynamics.pseudoOrderedSet`.
- `Dynamics.nonempty_omegaLimitPt_of_isBounded_posOrbit`,
  `Dynamics.mem_singletonOmegaSet_iff_exists_stationaryPt_tendsto`,
  `Dynamics.not_mem_singletonOmegaSet_of_disjoint_stationarySet`,
  `Dynamics.measurableSet_singletonOmegaSet_of_proper`,
  `Dynamics.measurableSet_singletonOmegaSet`: equilibrium convergence for bounded orbits and
  universal Borel measurability of `Dynamics.singletonOmegaSet`.
- `Dynamics.mem_pseudoOrderedSet_or_stationarySet_of_tendsto`,
  `Dynamics.IsKCone.mem_pseudoOrderedSet_or_stationarySet_of_tendsto`: the
  Hirsch–Sanchez–Feng–Wang–Wu collinearity lemma.
- `Dynamics.rankTwoDiagLin`, `Dynamics.rankTwoLinearConeFlow`,
  `Dynamics.satisfiesHighRankConeHyp_rankTwoLinearConeFlow`,
  `Dynamics.nonempty_pseudoOrderedSet_rankTwoLinearConeFlow`,
  `Dynamics.nonempty_singletonOmegaSet_rankTwoLinearConeFlow`: concrete rank-$2$ strongly monotone
  smooth flow witness in $\mathbb{R}^3$.
-/

@[expose] public section

open Filter Function Set Topology
open scoped NNReal ContDiff

namespace Dynamics

/-! ### 1. $C^2$ regularity implies $C^{1,\alpha}$ and $C^{1,1}$ flow smoothness -/

section SmoothFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Downward monotonicity of `IsC1AlphaFlow` in the Hölder exponent $\alpha \in (0, 1]$. -/
theorem IsC1AlphaFlow.mono_exponent {α β : ℝ} {Φ : Flow ℝ E} (h : IsC1AlphaFlow β Φ)
    (hα : 0 < α) (hαβ : α ≤ β) : IsC1AlphaFlow α Φ :=
  isC1AlphaFlow_iff.mpr
    ⟨⟨hα, hαβ.trans h.alpha_le_one⟩, h.contDiffHolder.mono_exponent (Real.toNNReal_mono hαβ)⟩

/-- Every jointly $C^2$ continuous flow $\Phi : \mathbb{R} \times E \to E$ on a real normed space
is $C^{1,\alpha}$-smooth for every $\alpha \in (0, 1]$. -/
theorem isC1AlphaFlow_of_contDiff_two {α : ℝ} {Φ : Flow ℝ E} (hα : α ∈ Ioc 0 1)
    (hΦ : ContDiff ℝ 2 (uncurry Φ)) : IsC1AlphaFlow α Φ := by
  rw [isC1AlphaFlow_iff]
  refine ⟨hα, ?_⟩
  have hΦ' : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞ω) (uncurry Φ) := hΦ
  exact PaperLib.ContDiff.contDiffHolder_of_succ hΦ' (Real.toNNReal_le_one.mpr hα.2)

/-- Every jointly $C^2$ continuous flow $\Phi : \mathbb{R} \times E \to E$ on a real normed space
is $C^{1,1}$-smooth (`IsC1AlphaFlow 1 Φ`). -/
theorem isC1AlphaFlow_one_of_contDiff_two {Φ : Flow ℝ E}
    (hΦ : ContDiff ℝ 2 (uncurry Φ)) : IsC1AlphaFlow 1 Φ :=
  isC1AlphaFlow_of_contDiff_two ⟨zero_lt_one, le_rfl⟩ hΦ

end SmoothFlow

/-! ### 2. Monotonicity, openness, Borel measurability, and invariance of `pseudoOrderedSet` -/

section PseudoOrderedMonotone

variable {E : Type*} [Sub E] [TopologicalSpace E]

/-- Under cone monotonicity, a point $x$ belongs to the pseudo-ordered locus $Q_C(\Phi)$ if and
only if its two-sided real orbit contains a pair of distinct $C$-ordered points. -/
theorem mem_pseudoOrderedSet_iff_exists_real {C : Set E} {Φ : Flow ℝ E}
    (hΦ : IsConeMonotone C Φ) {x : E} :
    x ∈ pseudoOrderedSet C Φ ↔
      ∃ t₁ t₂ : ℝ, Φ t₁ x ≠ Φ t₂ x ∧ ConeOrdered C (Φ t₁ x) (Φ t₂ x) := by
  rw [mem_pseudoOrderedSet_iff]
  refine ⟨fun ⟨t₁, _, t₂, _, hne, hord⟩ ↦ ⟨t₁, t₂, hne, hord⟩, fun ⟨t₁, t₂, hne, hord⟩ ↦ ?_⟩
  set T : ℝ := max 0 (max (-t₁) (-t₂))
  have hT : 0 ≤ T := le_max_left 0 _
  have ht₁ : 0 ≤ T + t₁ := by
    have : -t₁ ≤ T := (le_max_left (-t₁) (-t₂)).trans (le_max_right 0 _)
    linarith
  have ht₂ : 0 ≤ T + t₂ := by
    have : -t₂ ≤ T := (le_max_right (-t₁) (-t₂)).trans (le_max_right 0 _)
    linarith
  refine ⟨T + t₁, ht₁, T + t₂, ht₂, ?_, ?_⟩
  · rw [Φ.map_add, Φ.map_add]
    exact fun h ↦ hne ((Φ.toHomeomorph T).injective h)
  · rw [Φ.map_add, Φ.map_add]
    exact hΦ hord hT

/-- Under cone monotonicity, membership in $Q_C(\Phi)$ is invariant along two-sided orbits. -/
theorem apply_mem_pseudoOrderedSet_iff {C : Set E} {Φ : Flow ℝ E}
    (hΦ : IsConeMonotone C Φ) (t : ℝ) (x : E) :
    Φ t x ∈ pseudoOrderedSet C Φ ↔ x ∈ pseudoOrderedSet C Φ := by
  rw [mem_pseudoOrderedSet_iff_exists_real hΦ, mem_pseudoOrderedSet_iff_exists_real hΦ]
  refine ⟨fun ⟨s₁, s₂, hne, hord⟩ ↦ ⟨s₁ + t, s₂ + t, ?_, ?_⟩,
    fun ⟨t₁, t₂, hne, hord⟩ ↦ ⟨t₁ - t, t₂ - t, ?_, ?_⟩⟩
  · rwa [Φ.map_add, Φ.map_add]
  · rwa [Φ.map_add, Φ.map_add]
  · simpa only [← Φ.map_add, sub_add_cancel] using hne
  · simpa only [← Φ.map_add, sub_add_cancel] using hord

/-- Under cone monotonicity, the pseudo-ordered locus $Q_C(\Phi)$ is $\Phi$-invariant. -/
theorem isInvariant_pseudoOrderedSet {C : Set E} {Φ : Flow ℝ E}
    (hΦ : IsConeMonotone C Φ) : IsInvariant Φ (pseudoOrderedSet C Φ) :=
  fun t x hx ↦ (apply_mem_pseudoOrderedSet_iff hΦ t x).mpr hx

end PseudoOrderedMonotone

section StrongImpliesMonotone

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E]

/-- Every strongly $C$-monotone flow is $C$-monotone whenever $0 \in C$. -/
theorem IsStronglyConeMonotone.isConeMonotone {C : Set E} {Φ : Flow ℝ E}
    (hΦ : IsStronglyConeMonotone C Φ) (h0 : (0 : E) ∈ C) : IsConeMonotone C Φ := by
  rw [isConeMonotone_def]
  intro x y t hxy ht
  by_cases hne : x = y
  · subst hne
    rw [coneOrdered_iff, sub_self]
    exact h0
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa only [Φ.map_zero_apply] using hxy
    · exact (hΦ hne hxy ht_pos).coneOrdered

end StrongImpliesMonotone

section PseudoOrderedOpen

variable {E : Type*} [Sub E] [TopologicalSpace E] [ContinuousSub E] [T2Space E]

/-- Under strong cone monotonicity on a Hausdorff space with continuous subtraction, the
pseudo-ordered locus $Q_C(\Phi)$ is open. -/
theorem isOpen_pseudoOrderedSet {C : Set E} {Φ : Flow ℝ E}
    (hΦ : IsStronglyConeMonotone C Φ) : IsOpen (pseudoOrderedSet C Φ) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨t₁, ht₁, t₂, ht₂, hne, hord⟩ := mem_pseudoOrderedSet_iff.mp hx
  have hstrong : ConeStronglyOrdered C (Φ (1 + t₁) x) (Φ (1 + t₂) x) := by
    rw [Φ.map_add, Φ.map_add]
    exact hΦ hne hord zero_lt_one
  have hne' : Φ (1 + t₁) x ≠ Φ (1 + t₂) x := by
    rw [Φ.map_add, Φ.map_add]
    exact fun h ↦ hne ((Φ.toHomeomorph 1).injective h)
  set U : Set E :=
    {w : E | Φ (1 + t₁) w ≠ Φ (1 + t₂) w} ∩
      (fun w : E ↦ Φ (1 + t₁) w - Φ (1 + t₂) w) ⁻¹' interior C
  have hU_open : IsOpen U :=
    (isOpen_ne_fun (Φ.continuous_toFun _) (Φ.continuous_toFun _)).inter
      (isOpen_interior.preimage ((Φ.continuous_toFun _).sub (Φ.continuous_toFun _)))
  refine ⟨U, ?_, hU_open, hne', coneStronglyOrdered_iff.mp hstrong⟩
  rintro w ⟨hw_ne, hw_int⟩
  exact mem_pseudoOrderedSet_iff.mpr
    ⟨1 + t₁, by linarith, 1 + t₂, by linarith, hw_ne, interior_subset hw_int⟩

/-- Under strong cone monotonicity, if an $\omega$-limit point $z \in \omega(x)$ belongs to
$Q_C(\Phi)$, then $x \in Q_C(\Phi)$. -/
theorem mem_pseudoOrderedSet_of_mem_omegaLimitPt {C : Set E} {Φ : Flow ℝ E}
    (hΦ : IsStronglyConeMonotone C Φ) {x z : E} (hz : z ∈ Φ.omegaLimitPt x)
    (hzQ : z ∈ pseudoOrderedSet C Φ) : x ∈ pseudoOrderedSet C Φ := by
  have hcl := Flow.mem_omegaLimitPt_iff_mapClusterPt.mp hz
  have hfreq := mapClusterPt_iff_frequently.mp hcl (pseudoOrderedSet C Φ)
    ((isOpen_pseudoOrderedSet hΦ).mem_nhds hzQ)
  obtain ⟨τ, hτ, hΦτ⟩ := frequently_atTop.mp hfreq 0
  obtain ⟨t₁, ht₁, t₂, ht₂, hne, hord⟩ := mem_pseudoOrderedSet_iff.mp hΦτ
  refine mem_pseudoOrderedSet_iff.mpr ⟨t₁ + τ, add_nonneg ht₁ hτ, t₂ + τ, add_nonneg ht₂ hτ, ?_, ?_⟩
  · rwa [Φ.map_add, Φ.map_add]
  · rwa [Φ.map_add, Φ.map_add]

end PseudoOrderedOpen

section PseudoOrderedMeasurable

variable {E : Type*} [Sub E] [TopologicalSpace E] [ContinuousSub E] [T2Space E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Under strong cone monotonicity on a Hausdorff opens-measurable space with continuous
subtraction, the pseudo-ordered locus $Q_C(\Phi)$ is measurable. -/
theorem measurableSet_pseudoOrderedSet {C : Set E} {Φ : Flow ℝ E}
    (hΦ : IsStronglyConeMonotone C Φ) : MeasurableSet (pseudoOrderedSet C Φ) :=
  (isOpen_pseudoOrderedSet hΦ).measurableSet

end PseudoOrderedMeasurable

section NormedConeMonotone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convenience wrapper deducing `IsConeMonotone` from `IsKCone` and `IsStronglyConeMonotone`. -/
theorem IsKCone.isConeMonotone_of_isStronglyConeMonotone {k : ℕ} {C : Set E} {Φ : Flow ℝ E}
    (hC : IsKCone k C) (hΦ : IsStronglyConeMonotone C Φ) : IsConeMonotone C Φ :=
  hΦ.isConeMonotone hC.zero_mem

/-- Every flow satisfying `SatisfiesHighRankConeHyp` is monotone with respect to $C$. -/
theorem SatisfiesHighRankConeHyp.isConeMonotone {k : ℕ} {α : ℝ} {C : Set E} {Φ : Flow ℝ E}
    (h : SatisfiesHighRankConeHyp k α C Φ) : IsConeMonotone C Φ :=
  h.isKCone.isConeMonotone_of_isStronglyConeMonotone h.isStronglyConeMonotone

/-- **Initial-velocity criterion for `pseudoOrderedSet`**: if $C$ is closed under real scalar
multiplication and the trajectory $t \mapsto \Phi_t(y)$ has derivative $v_y \in \mathrm{int}(C)
\setminus \{0\}$ at $t = 0$, then $y \in Q_C(\Phi)$. -/
theorem mem_pseudoOrderedSet_of_hasDerivAt_mem_interior {C : Set E} {Φ : Flow ℝ E} {y vy : E}
    (hsmul : ∀ v ∈ C, ∀ l : ℝ, l • v ∈ C)
    (hderiv : HasDerivAt (fun t : ℝ ↦ Φ t y) vy 0)
    (hvy : vy ∈ interior C) (hvy0 : vy ≠ 0) :
    y ∈ pseudoOrderedSet C Φ := by
  have hopen : IsOpen (interior C \ {0}) := isOpen_interior.sdiff isClosed_singleton
  have hlim : Tendsto (fun h : ℝ ↦ h⁻¹ • (Φ (0 + h) y - Φ 0 y)) (𝓝[>] 0) (𝓝 vy) :=
    hderiv.tendsto_slope_zero_right
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0,
      h⁻¹ • (Φ (0 + h) y - Φ 0 y) ∈ interior C \ {0} ∧ 0 < h :=
    (hlim.eventually (hopen.mem_nhds ⟨hvy, hvy0⟩)).and self_mem_nhdsWithin
  obtain ⟨h, ⟨⟨hh_int, hh_ne⟩, hh_pos⟩⟩ := hev.exists
  rw [zero_add] at hh_int hh_ne
  refine mem_pseudoOrderedSet_iff.mpr ⟨h, hh_pos.le, 0, le_rfl, ?_, ?_⟩
  · intro heq
    apply hh_ne
    simp [heq]
  · rw [coneOrdered_iff, ← smul_inv_smul₀ hh_pos.ne' (Φ h y - Φ 0 y)]
    exact hsmul _ (interior_subset hh_int) h

/-- Specialization of `mem_pseudoOrderedSet_of_hasDerivAt_mem_interior` to any $k$-cone $C$. -/
theorem IsKCone.mem_pseudoOrderedSet_of_hasDerivAt_mem_interior {k : ℕ} {C : Set E} {Φ : Flow ℝ E}
    {y vy : E} (hC : IsKCone k C) (hderiv : HasDerivAt (fun t : ℝ ↦ Φ t y) vy 0)
    (hvy : vy ∈ interior C) (hvy0 : vy ≠ 0) :
    y ∈ pseudoOrderedSet C Φ :=
  Dynamics.mem_pseudoOrderedSet_of_hasDerivAt_mem_interior
    (fun _ hv l ↦ hC.smul_mem hv l) hderiv hvy hvy0

end NormedConeMonotone

/-! ### 3. Universal Borel measurability and equilibrium convergence for `singletonOmegaSet` -/

section SingletonOmegaProper

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- On a proper metric space, every bounded forward orbit has a nonempty $\omega$-limit set. -/
theorem nonempty_omegaLimitPt_of_isBounded_posOrbit {Φ : Flow ℝ X} {x : X}
    (hbdd : Bornology.IsBounded (Φ.posOrbit x)) : (Φ.omegaLimitPt x).Nonempty := by
  have hev : ∀ᶠ t : ℝ in atTop, Φ t x ∈ closure (Φ.posOrbit x) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact subset_closure (Φ.apply_mem_posOrbit ht)
  obtain ⟨z, -, hz⟩ :=
    hbdd.isCompact_closure.exists_mapClusterPt_of_frequently
      (f := fun t : ℝ ↦ Φ t x) hev.frequently
  exact ⟨z, Flow.mem_omegaLimitPt_iff_mapClusterPt.mpr hz⟩

/-- On a proper metric space, a point $x$ with bounded forward orbit $\mathcal{O}^+(x)$ belongs to
$S(\Phi)$ if and only if $\Phi_t(x)$ converges as $t \to \infty$ to some equilibrium
$p \in \mathcal{E}(\Phi)$. -/
theorem mem_singletonOmegaSet_iff_exists_stationaryPt_tendsto {Φ : Flow ℝ X} {x : X}
    (hbdd : Bornology.IsBounded (Φ.posOrbit x)) :
    x ∈ singletonOmegaSet Φ ↔
      ∃ p ∈ Φ.stationarySet, Tendsto (fun t : ℝ ↦ Φ t x) atTop (𝓝 p) := by
  rw [mem_singletonOmegaSet_iff]
  constructor
  · rintro ⟨p, hp⟩
    have hev : ∀ᶠ t : ℝ in atTop, Φ t x ∈ closure (Φ.posOrbit x) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact subset_closure (Φ.apply_mem_posOrbit ht)
    have hlim : Tendsto (fun t : ℝ ↦ Φ t x) atTop (𝓝 p) := by
      refine hbdd.isCompact_closure.tendsto_nhds_of_unique_mapClusterPt hev fun y _ hy ↦ ?_
      have hy_mem : y ∈ Φ.omegaLimitPt x := Flow.mem_omegaLimitPt_iff_mapClusterPt.mpr hy
      rwa [hp, mem_singleton_iff] at hy_mem
    exact ⟨p, Flow.mem_stationarySet_iff.mpr (Flow.isStationaryPt_of_tendsto_atTop hlim), hlim⟩
  · rintro ⟨p, -, hlim⟩
    refine ⟨p, Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr ?_)⟩
    · rw [Flow.mem_omegaLimitPt_iff_mapClusterPt] at hy
      exact mem_singleton_iff.mpr
        (eq_of_nhds_neBot (Filter.NeBot.mono hy (inf_le_inf_left _ hlim)))
    · exact Flow.mem_omegaLimitPt_iff_mapClusterPt.mpr hlim.mapClusterPt

/-- If $\mathcal{O}^+(x)$ is bounded in a proper metric space and $\omega(x)$ is disjoint from the
stationary set $\mathcal{E}(\Phi)$, then $x \notin S(\Phi)$. -/
theorem not_mem_singletonOmegaSet_of_disjoint_stationarySet {Φ : Flow ℝ X} {x : X}
    (hbdd : Bornology.IsBounded (Φ.posOrbit x))
    (hdisj : Disjoint (Φ.omegaLimitPt x) Φ.stationarySet) :
    x ∉ singletonOmegaSet Φ := by
  rw [mem_singletonOmegaSet_iff_exists_stationaryPt_tendsto hbdd]
  rintro ⟨p, hp_stat, hlim⟩
  exact disjoint_left.mp hdisj
    (Flow.mem_omegaLimitPt_iff_mapClusterPt.mpr hlim.mapClusterPt) hp_stat

end SingletonOmegaProper

section SingletonOmegaMeasurable

variable {X : Type*} [MetricSpace X] [ProperSpace X]

private lemma omegaLimitPt_inter_closedBall_nonempty_iff (Φ : Flow ℝ X) (c : X) (r : ℝ) (x : X) :
    (Φ.omegaLimitPt x ∩ Metric.closedBall c r).Nonempty ↔
      ∀ k N : ℕ, ∃ q : ℚ, (N : ℝ) ≤ q ∧
        Φ (q : ℝ) x ∈ ⋃ y ∈ Metric.closedBall c r, Metric.ball y (((k : ℝ) + 1)⁻¹) := by
  constructor
  · rintro ⟨z, hz_om, hz_ball⟩ k N
    set ε : ℝ := ((k : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hcl := Flow.mem_omegaLimitPt_iff_mapClusterPt.mp hz_om
    obtain ⟨t, htN, hΦt⟩ := frequently_atTop.mp
      (mapClusterPt_iff_frequently.mp hcl (Metric.ball z ε) (Metric.ball_mem_nhds z hε)) (N : ℝ)
    have hcont : Continuous (fun s : ℝ ↦ Φ s x) :=
      Φ.continuous continuous_id continuous_const
    have hnhds : (fun s : ℝ ↦ Φ s x) ⁻¹' Metric.ball z ε ∈ 𝓝 t :=
      (Metric.isOpen_ball.preimage hcont).mem_nhds hΦt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨q, htq, hqδ⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
    have hq_mem : (q : ℝ) ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htq)]
      linarith
    exact ⟨q, htN.trans htq.le, mem_biUnion hz_ball (hball hq_mem)⟩
  · intro h
    have hstep : ∀ k : ℕ, ∃ q : ℚ, ∃ y : X, (k : ℝ) ≤ q ∧ y ∈ Metric.closedBall c r ∧
        dist (Φ (q : ℝ) x) y < ((k : ℝ) + 1)⁻¹ := by
      intro k
      obtain ⟨q, hq, hmem⟩ := h k k
      obtain ⟨y, hy, hdist⟩ := mem_iUnion₂.mp hmem
      exact ⟨q, y, hq, hy, Metric.mem_ball.mp hdist⟩
    choose q y hq hy hdist using hstep
    obtain ⟨z, hz_ball, φ, hφ_mono, hy_lim⟩ :=
      (isCompact_closedBall c r).tendsto_subseq hy
    have hq_top : Tendsto (fun m : ℕ ↦ (q (φ m) : ℝ)) atTop atTop :=
      tendsto_atTop_mono
        (fun m ↦ (Nat.cast_le.mpr (hφ_mono.id_le m)).trans (hq (φ m)))
        tendsto_natCast_atTop_atTop
    have hinv_lim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hdist_y : Tendsto (fun m : ℕ ↦ dist (y (φ m)) z) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hy_lim
    have hdist_Φ : Tendsto (fun m : ℕ ↦ dist (Φ (q (φ m) : ℝ) x) z) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) (by simpa using hinv_lim.add hdist_y)
      have hm_le : ((φ m : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := by
        have : (m : ℝ) + 1 ≤ (φ m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (hφ_mono.id_le m)
        exact inv_anti₀ (by positivity) this
      exact (dist_triangle (Φ (q (φ m) : ℝ) x) (y (φ m)) z).trans
        (add_le_add ((hdist (φ m)).le.trans hm_le) le_rfl)
    exact ⟨z, (Φ.mem_omegaLimitPt_iff_exists_seq).mpr
      ⟨fun m ↦ (q (φ m) : ℝ), hq_top, tendsto_iff_dist_tendsto_zero.mpr hdist_Φ⟩, hz_ball⟩

private lemma measurableSet_omegaLimitPt_inter_closedBall_nonempty
    [MeasurableSpace X] [OpensMeasurableSpace X] (Φ : Flow ℝ X) (c : X) (r : ℝ) :
    MeasurableSet {x : X | (Φ.omegaLimitPt x ∩ Metric.closedBall c r).Nonempty} := by
  have hEq : {x : X | (Φ.omegaLimitPt x ∩ Metric.closedBall c r).Nonempty} =
      ⋂ (k : ℕ) (N : ℕ), ⋃ q : {q : ℚ // (N : ℝ) ≤ q},
        (Φ (q.1 : ℝ)) ⁻¹' (⋃ y ∈ Metric.closedBall c r, Metric.ball y (((k : ℝ) + 1)⁻¹)) := by
    ext x
    simp only [Set.mem_ofPred_eq, omegaLimitPt_inter_closedBall_nonempty_iff, mem_iInter,
      mem_iUnion, Subtype.exists, mem_preimage]
    exact ⟨fun h k N ↦ let ⟨q, hq, hmem⟩ := h k N; ⟨q, hq, hmem⟩,
      fun h k N ↦ let ⟨q, hq, hmem⟩ := h k N; ⟨q, hq, hmem⟩⟩
  rw [hEq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun q ↦ ?_
  exact ((isOpen_biUnion fun y _ ↦ Metric.isOpen_ball).preimage
    (Φ.continuous_toFun _)).measurableSet

/-- **Universal Borel measurability of `singletonOmegaSet` on separable proper metric spaces**:
for every continuous flow $\Phi$ on a separable proper metric space $X$ with an opens-measurable
structure, the singleton-$\omega$-limit locus $S(\Phi)$ is measurable. -/
theorem measurableSet_singletonOmegaSet_of_proper [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Φ : Flow ℝ X) :
    MeasurableSet (singletonOmegaSet Φ) := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable ↥s := hs_count.to_subtype
  let I := {p : ↥s × ℚ // (0 : ℝ) < (p.2 : ℝ)}
  let c : I → X := fun i ↦ i.1.1.1
  let r : I → ℝ := fun i ↦ i.1.2
  let M : I → Set X := fun i ↦
    {x : X | (Φ.omegaLimitPt x ∩ Metric.closedBall (c i) (r i)).Nonempty}
  let P := {ij : I × I //
    Disjoint (Metric.closedBall (c ij.1) (r ij.1)) (Metric.closedBall (c ij.2) (r ij.2))}
  have hM_meas : ∀ i : I, MeasurableSet (M i) :=
    fun i ↦ measurableSet_omegaLimitPt_inter_closedBall_nonempty Φ (c i) (r i)
  have hnonempty_iff : ∀ x : X, (Φ.omegaLimitPt x).Nonempty ↔ x ∈ ⋃ i : I, M i := by
    intro x
    simp only [mem_iUnion, M, Set.mem_ofPred_eq]
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨_, z, hz, _⟩ ↦ ⟨z, hz⟩⟩
    obtain ⟨w, hw, hdist⟩ :=
      Metric.mem_closure_iff.mp (hs_dense z) 1 zero_lt_one
    refine ⟨⟨(⟨w, hw⟩, (1 : ℚ)), by norm_num⟩, z, hz, ?_⟩
    simpa [c, r, Metric.mem_closedBall] using hdist.le
  have hsub_iff : ∀ x : X, (Φ.omegaLimitPt x).Subsingleton ↔
      x ∉ ⋃ p : P, M p.1.1 ∩ M p.1.2 := by
    intro x
    simp only [mem_iUnion, mem_inter_iff, not_exists, not_and, M, Set.mem_ofPred_eq]
    constructor
    · rintro hsub ⟨⟨i, j⟩, hdisj⟩ ⟨z₁, hz₁_om, hz₁_b⟩ ⟨z₂, hz₂_om, hz₂_b⟩
      have heq : z₁ = z₂ := hsub hz₁_om hz₂_om
      exact disjoint_left.mp hdisj hz₁_b (heq ▸ hz₂_b)
    · intro hsep z₁ hz₁ z₂ hz₂
      by_contra hne
      have hd : 0 < dist z₁ z₂ / 4 := div_pos (dist_pos.mpr hne) (by norm_num)
      obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hd
      obtain ⟨w₁, hw₁, hd₁⟩ :=
        Metric.mem_closure_iff.mp (hs_dense z₁) (q : ℝ) hq_pos
      obtain ⟨w₂, hw₂, hd₂⟩ :=
        Metric.mem_closure_iff.mp (hs_dense z₂) (q : ℝ) hq_pos
      let i₁ : I := ⟨(⟨w₁, hw₁⟩, q), hq_pos⟩
      let i₂ : I := ⟨(⟨w₂, hw₂⟩, q), hq_pos⟩
      have hdisj : Disjoint (Metric.closedBall (c i₁) (r i₁))
          (Metric.closedBall (c i₂) (r i₂)) := by
        rw [disjoint_left]
        intro u hu₁ hu₂
        rw [Metric.mem_closedBall] at hu₁ hu₂
        have htri₁ : dist z₁ u ≤ dist z₁ w₁ + dist u w₁ := by
          simpa [dist_comm u w₁] using dist_triangle z₁ w₁ u
        have htri₂ : dist u z₂ ≤ dist u w₂ + dist z₂ w₂ := by
          simpa [dist_comm z₂ w₂] using dist_triangle u w₂ z₂
        have htot : dist z₁ z₂ ≤ dist z₁ u + dist u z₂ := dist_triangle z₁ u z₂
        linarith
      exact hsep ⟨(i₁, i₂), hdisj⟩
        ⟨z₁, hz₁, Metric.mem_closedBall.mpr hd₁.le⟩
        ⟨z₂, hz₂, Metric.mem_closedBall.mpr hd₂.le⟩
  have hEq : singletonOmegaSet Φ =
      (⋃ i : I, M i) \ (⋃ p : P, M p.1.1 ∩ M p.1.2) := by
    ext x
    rw [mem_singletonOmegaSet_iff, Set.mem_sdiff, ← hnonempty_iff x, ← hsub_iff x]
    exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ ⟨singleton_nonempty p, subsingleton_singleton⟩,
      fun ⟨⟨p, hp⟩, hsub⟩ ↦
        ⟨p, Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (hsub hy hp))
          (singleton_subset_iff.mpr hp)⟩⟩
  rw [hEq]
  exact (MeasurableSet.iUnion hM_meas).diff
    (MeasurableSet.iUnion fun p : P ↦ (hM_meas p.1.1).inter (hM_meas p.1.2))

end SingletonOmegaMeasurable

section SingletonOmegaEuclidean

/-- On finite-dimensional Euclidean space $\mathbb{R}^n$, the singleton-$\omega$-limit locus
$S(\Phi)$ of every continuous flow $\Phi$ is a Borel measurable set. -/
theorem measurableSet_singletonOmegaSet {n : ℕ}
    (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) :
    MeasurableSet (singletonOmegaSet Φ) :=
  measurableSet_singletonOmegaSet_of_proper Φ

end SingletonOmegaEuclidean

/-! ### 4. Hirsch–Sanchez–Feng–Wang–Wu collinearity lemma -/

section Collinearity

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- **Hirsch–Sanchez–Feng–Wang–Wu collinearity lemma**: if $C \subseteq E$ is closed and contains
$0$, $\Phi$ is strongly $C$-monotone, $x \neq y$ satisfy $y \sim_C x$, and a sequence
$t_i \to \infty$ satisfies $\Phi_{t_i}(x) \to z$ and $\Phi_{t_i}(y) \to z$, then
$z \in Q_C(\Phi) \cup \mathcal{E}(\Phi)$. -/
theorem mem_pseudoOrderedSet_or_stationarySet_of_tendsto {C : Set E} {Φ : Flow ℝ E}
    (hC_closed : IsClosed C) (h0 : (0 : E) ∈ C) (hΦ : IsStronglyConeMonotone C Φ)
    {x y z : E} (hne : x ≠ y) (hord : ConeOrdered C y x)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hx : Tendsto (fun i : ℕ ↦ Φ (t i) x) atTop (𝓝 z))
    (hy : Tendsto (fun i : ℕ ↦ Φ (t i) y) atTop (𝓝 z)) :
    z ∈ pseudoOrderedSet C Φ ∪ Φ.stationarySet := by
  have hmono : IsConeMonotone C Φ := hΦ.isConeMonotone h0
  have hint : Φ 1 y - Φ 1 x ∈ interior C :=
    coneStronglyOrdered_iff.mp (hΦ hne.symm hord zero_lt_one)
  let g : ℝ → E := fun τ ↦ Φ 1 y - Φ (1 + τ) x
  have hg_cont : Continuous g :=
    continuous_const.sub (Φ.continuous (continuous_const.add continuous_id) continuous_const)
  have hg0 : g 0 ∈ interior C := by simpa [g] using hint
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp ((isOpen_interior.preimage hg_cont).mem_nhds hg0)
  set δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hlim_diff : ∀ τ ∈ Icc (-δ) δ, z - Φ τ z ∈ C := by
    intro τ hτ
    have hτ_ball : τ ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_le.mpr hτ).trans_lt (half_lt_self hr)
    have hord_τ : ConeOrdered C (Φ 1 y) (Φ (1 + τ) x) :=
      coneOrdered_iff.mpr (interior_subset (hball hτ_ball))
    have hev : ∀ᶠ i : ℕ in atTop, Φ (t i) y - Φ τ (Φ (t i) x) ∈ C := by
      filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ))] with i hi
      have hstep := coneOrdered_iff.mp (hmono hord_τ (sub_nonneg.mpr hi))
      have hy_eq : Φ (t i - 1) (Φ 1 y) = Φ (t i) y := by
        rw [← Φ.map_add, sub_add_cancel]
      have hx_eq : Φ (t i - 1) (Φ (1 + τ) x) = Φ τ (Φ (t i) x) := by
        rw [← Φ.map_add, ← Φ.map_add]
        exact congrArg (fun s : ℝ ↦ Φ s x) (by ring)
      rwa [hy_eq, hx_eq] at hstep
    have hlim_i : Tendsto (fun i : ℕ ↦ Φ (t i) y - Φ τ (Φ (t i) x)) atTop (𝓝 (z - Φ τ z)) :=
      hy.sub (((Φ.continuous_toFun τ).tendsto z).comp hx)
    exact hC_closed.mem_of_tendsto hlim_i hev
  by_cases hz_stat : z ∈ Φ.stationarySet
  · exact Or.inr hz_stat
  · refine Or.inl ?_
    have hexists_τ : ∃ τ ∈ Icc (-δ) δ, Φ τ z ≠ z := by
      by_contra! hall
      apply hz_stat
      rw [Flow.mem_stationarySet_iff, Flow.isStationaryPt_iff]
      intro s
      obtain ⟨N, hN⟩ := exists_nat_gt (|s| / δ)
      set m : ℕ := N + 1
      have hm_pos : 0 < (m : ℝ) := by positivity
      have hsm_abs : |s / (m : ℝ)| ≤ δ := by
        rw [abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos, mul_comm]
        have hlt : |s| / δ < (m : ℝ) := by
          have : (N : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self N
          exact hN.trans this
        exact (div_lt_iff₀ hδ).mp hlt |>.le
      have hper : s / (m : ℝ) ∈ Φ.periods z :=
        Φ.mem_periods.mpr (hall (s / (m : ℝ)) (abs_le.mp hsm_abs))
      have hnsmul : m • (s / (m : ℝ)) ∈ Φ.periods z := (Φ.periods z).nsmul_mem hper m
      rw [nsmul_eq_mul, mul_div_cancel₀ s hm_pos.ne'] at hnsmul
      exact Φ.mem_periods.mp hnsmul
    obtain ⟨τ, hτ_mem, hτ_ne⟩ := hexists_τ
    refine (mem_pseudoOrderedSet_iff_exists_real hmono).mpr ⟨0, τ, ?_, ?_⟩
    · simpa [Φ.map_zero_apply] using hτ_ne.symm
    · simpa [coneOrdered_iff, Φ.map_zero_apply] using hlim_diff τ hτ_mem

end Collinearity

section CollinearityKCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Specialization of the collinearity lemma to any $k$-cone $C$. -/
theorem IsKCone.mem_pseudoOrderedSet_or_stationarySet_of_tendsto {k : ℕ} {C : Set E}
    {Φ : Flow ℝ E} (hC : IsKCone k C) (hΦ : IsStronglyConeMonotone C Φ)
    {x y z : E} (hne : x ≠ y) (hord : ConeOrdered C y x)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hx : Tendsto (fun i : ℕ ↦ Φ (t i) x) atTop (𝓝 z))
    (hy : Tendsto (fun i : ℕ ↦ Φ (t i) y) atTop (𝓝 z)) :
    z ∈ pseudoOrderedSet C Φ ∪ Φ.stationarySet :=
  Dynamics.mem_pseudoOrderedSet_or_stationarySet_of_tendsto
    hC.isClosed hC.zero_mem hΦ hne hord ht hx hy

end CollinearityKCone

/-! ### 5. Concrete rank-$2$ strongly cone-monotone smooth flow witness in $\mathbb{R}^3$ -/

section RankTwoWitness

/-- Spatial continuous linear evolution operator
$L_t(x) = (e^{-t} x_0, e^{-t} x_1, e^{-2t} x_2)$ on $\mathbb{R}^3$ generating
`rankTwoLinearConeFlow`. -/
noncomputable def rankTwoDiagLin (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      Real.exp (![(-1 : ℝ), -1, -2] i * t) •
        (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)

theorem rankTwoDiagLin_def (t : ℝ) :
    rankTwoDiagLin t =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 ↦
          Real.exp (![(-1 : ℝ), -1, -2] i * t) •
            (ContinuousLinearMap.proj i).comp
              (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap) := rfl

@[simp, grind =]
theorem rankTwoDiagLin_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    rankTwoDiagLin t x i = Real.exp (![(-1 : ℝ), -1, -2] i * t) * x i := rfl

/-- Joint $C^2$ smoothness of `(t, x) ↦ rankTwoDiagLin t x`. -/
theorem contDiff_uncurry_rankTwoDiagLin :
    ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ rankTwoDiagLin p.1 p.2) := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ rankTwoDiagLin p.1 p.2) =
      ⇑e.symm ∘ fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        fun i : Fin 3 ↦ Real.exp (![(-1 : ℝ), -1, -2] i * p.1) * e p.2 i := rfl
  rw [heq]
  refine e.symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have hexp : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (![(-1 : ℝ), -1, -2] i * p.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  have hcoord : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ e p.2 i) :=
    ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap).contDiff.comp contDiff_snd
  exact hexp.mul hcoord

/-- Concrete diagonal linear contracting flow $\Phi_t(x) = (e^{-t} x_0, e^{-t} x_1, e^{-2t} x_2)$
on $\mathbb{R}^3$, which is strongly monotone and linearly cone-contracting with respect to the
$2$-solid quadratic cone $C^-(\mathrm{diag}(-1, -1, 1))$. -/
noncomputable def rankTwoLinearConeFlow : Flow ℝ (EuclideanSpace ℝ (Fin 3)) where
  toFun t x := rankTwoDiagLin t x
  cont' := contDiff_uncurry_rankTwoDiagLin.continuous
  map_add' t₁ t₂ x := by
    ext i
    simp only [rankTwoDiagLin_apply, mul_add, Real.exp_add, mul_assoc]
  map_zero' x := by
    ext i
    simp [rankTwoDiagLin_apply]

theorem rankTwoLinearConeFlow_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rankTwoLinearConeFlow t x = rankTwoDiagLin t x := rfl

@[simp, grind =]
theorem rankTwoLinearConeFlow_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    rankTwoLinearConeFlow t x i = Real.exp (![(-1 : ℝ), -1, -2] i * t) * x i := rfl

/-- Joint $C^2$ smoothness of `rankTwoLinearConeFlow`. -/
theorem contDiff_rankTwoLinearConeFlow :
    ContDiff ℝ 2 (uncurry rankTwoLinearConeFlow) :=
  contDiff_uncurry_rankTwoDiagLin

private lemma rankTwoCone_val_zero : (![(-1 : ℝ), -1, 1] : Fin 3 → ℝ) 0 = -1 := rfl

private lemma rankTwoCone_val_one : (![(-1 : ℝ), -1, 1] : Fin 3 → ℝ) 1 = -1 := rfl

private lemma rankTwoCone_val_two : (![(-1 : ℝ), -1, 1] : Fin 3 → ℝ) 2 = 1 := rfl

private lemma rankTwoRate_val_zero : (![(-1 : ℝ), -1, -2] : Fin 3 → ℝ) 0 = -1 := rfl

private lemma rankTwoRate_val_one : (![(-1 : ℝ), -1, -2] : Fin 3 → ℝ) 1 = -1 := rfl

private lemma rankTwoRate_val_two : (![(-1 : ℝ), -1, -2] : Fin 3 → ℝ) 2 = -2 := rfl

private lemma rankTwoLinearConeFlow_mem_interior {t : ℝ} (ht : 0 < t)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ quadraticCone (Matrix.diagonal ![-1, -1, 1]) \ {0}) :
    rankTwoLinearConeFlow t v ∈ interior (quadraticCone (Matrix.diagonal ![-1, -1, 1])) := by
  rcases hv with ⟨hvC, hv0⟩
  rw [mem_quadraticCone_diagonal_iff, Fin.sum_univ_three, rankTwoCone_val_zero,
    rankTwoCone_val_one, rankTwoCone_val_two] at hvC
  have hv2_le : (v 2) ^ 2 ≤ (v 0) ^ 2 + (v 1) ^ 2 := by linarith
  have hv01_pos : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0sq : (v 0) ^ 2 = 0 := by linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1sq : (v 1) ^ 2 = 0 := by linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h2sq : (v 2) ^ 2 = 0 := by linarith [sq_nonneg (v 2)]
    apply hv0
    ext i
    fin_cases i
    · exact sq_eq_zero_iff.mp h0sq
    · exact sq_eq_zero_iff.mp h1sq
    · exact sq_eq_zero_iff.mp h2sq
  apply subset_interior_quadraticCone
  rw [Set.mem_ofPred_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hsum : star (rankTwoLinearConeFlow t v).ofLp ⬝ᵥ
      (Matrix.toEuclideanLin (Matrix.diagonal ![-1, -1, 1]) (rankTwoLinearConeFlow t v)).ofLp =
      -(Real.exp (-t) * v 0) ^ 2 - (Real.exp (-t) * v 1) ^ 2 +
        (Real.exp (-2 * t) * v 2) ^ 2 := by
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, rankTwoLinearConeFlow_apply, rankTwoCone_val_zero,
      rankTwoCone_val_one, rankTwoCone_val_two, rankTwoRate_val_zero, rankTwoRate_val_one,
      rankTwoRate_val_two, neg_one_mul]
    ring
  rw [hsum]
  have hexp1 : (Real.exp (-t) * v 0) ^ 2 + (Real.exp (-t) * v 1) ^ 2 =
      Real.exp (-2 * t) * ((v 0) ^ 2 + (v 1) ^ 2) := by
    have hsq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [sq, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    calc (Real.exp (-t) * v 0) ^ 2 + (Real.exp (-t) * v 1) ^ 2
        = Real.exp (-t) ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
      _ = Real.exp (-2 * t) * ((v 0) ^ 2 + (v 1) ^ 2) := by rw [hsq]
  have hexp2 : (Real.exp (-2 * t) * v 2) ^ 2 = Real.exp (-4 * t) * (v 2) ^ 2 := by
    have hsq : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by
      rw [sq, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    calc (Real.exp (-2 * t) * v 2) ^ 2 = Real.exp (-2 * t) ^ 2 * (v 2) ^ 2 := by ring
      _ = Real.exp (-4 * t) * (v 2) ^ 2 := by rw [hsq]
  have hlt_exp : Real.exp (-4 * t) < Real.exp (-2 * t) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hstep1 : Real.exp (-4 * t) * (v 2) ^ 2 ≤ Real.exp (-4 * t) * ((v 0) ^ 2 + (v 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hv2_le (Real.exp_pos _).le
  have hstep2 : Real.exp (-4 * t) * ((v 0) ^ 2 + (v 1) ^ 2) <
      Real.exp (-2 * t) * ((v 0) ^ 2 + (v 1) ^ 2) :=
    mul_lt_mul_of_pos_right hlt_exp hv01_pos
  linarith

/-- The linear flow `rankTwoLinearConeFlow` on $\mathbb{R}^3$ satisfies `SatisfiesHighRankConeHyp`
with rank $k = 2$, Hölder exponent $\alpha = 1$, and cone $C^-(\mathrm{diag}(-1, -1, 1))$. -/
theorem satisfiesHighRankConeHyp_rankTwoLinearConeFlow :
    SatisfiesHighRankConeHyp 2 1 (quadraticCone (Matrix.diagonal ![-1, -1, 1]))
      rankTwoLinearConeFlow := by
  rw [satisfiesHighRankConeHyp_iff]
  refine ⟨isKSolid_quadraticCone_fin3_rank2.2.1,
    isC1AlphaFlow_one_of_contDiff_two contDiff_rankTwoLinearConeFlow, ?_, ?_⟩
  · rw [isStronglyConeMonotone_def]
    intro x y t hne hord ht
    rw [coneStronglyOrdered_iff]
    have hsub : rankTwoLinearConeFlow t x - rankTwoLinearConeFlow t y =
        rankTwoLinearConeFlow t (x - y) := ((rankTwoDiagLin t).map_sub x y).symm
    rw [hsub]
    exact rankTwoLinearConeFlow_mem_interior ht ⟨coneOrdered_iff.mp hord, sub_ne_zero.mpr hne⟩
  · rw [hasLinearizedConeContraction_iff]
    refine ⟨fun t _ ↦ (rankTwoDiagLin t).differentiable, fun x t ht v hv ↦ ?_⟩
    have hfderiv : fderiv ℝ (rankTwoLinearConeFlow t) x = rankTwoDiagLin t :=
      (rankTwoDiagLin t).fderiv
    rw [hfderiv]
    exact rankTwoLinearConeFlow_mem_interior ht hv

/-- The pseudo-ordered locus of `rankTwoLinearConeFlow` with respect to
$C^-(\mathrm{diag}(-1, -1, 1))$ is nonempty. -/
theorem nonempty_pseudoOrderedSet_rankTwoLinearConeFlow :
    (pseudoOrderedSet (quadraticCone (Matrix.diagonal ![-1, -1, 1]))
      rankTwoLinearConeFlow).Nonempty := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hx₀0 : x₀ 0 = 1 := rfl
  have hx₀1 : x₀ 1 = 0 := rfl
  have hx₀2 : x₀ 2 = 0 := rfl
  refine ⟨x₀, mem_pseudoOrderedSet_iff.mpr ⟨1, zero_le_one, 0, le_rfl, ?_, ?_⟩⟩
  · intro heq
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) heq
    simp only [rankTwoLinearConeFlow_apply, rankTwoRate_val_zero, hx₀0, mul_one, mul_zero,
      Real.exp_zero] at h0
    exact (ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))) h0
  · rw [coneOrdered_iff, mem_quadraticCone_diagonal_iff, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, rankTwoLinearConeFlow_apply, rankTwoCone_val_zero,
      rankTwoCone_val_one, rankTwoCone_val_two, rankTwoRate_val_zero, hx₀0, hx₀1, hx₀2,
      mul_one, mul_zero, Real.exp_zero, sub_self]
    linarith [sq_nonneg (Real.exp (-1) - 1)]

/-- Every trajectory of `rankTwoLinearConeFlow` converges to $0 \in \mathbb{R}^3$ as
$t \to \infty$, so its singleton-$\omega$-limit locus equals the whole space $\mathbb{R}^3$. -/
theorem singletonOmegaSet_rankTwoLinearConeFlow :
    singletonOmegaSet rankTwoLinearConeFlow = Set.univ := by
  ext x
  simp only [mem_univ, iff_true, mem_singletonOmegaSet_iff]
  have hlim_coord : ∀ i : Fin 3,
      Tendsto (fun t : ℝ ↦ Real.exp (![(-1 : ℝ), -1, -2] i * t) * x i) atTop (𝓝 0) := by
    intro i
    have hneg : (![(-1 : ℝ), -1, -2] : Fin 3 → ℝ) i < 0 := by fin_cases i <;> norm_num
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (![(-1 : ℝ), -1, -2] i * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
    simpa using hexp.mul_const (x i)
  have hlim : Tendsto (fun t : ℝ ↦ rankTwoLinearConeFlow t x) atTop (𝓝 0) := by
    let e := EuclideanSpace.equiv (Fin 3) ℝ
    have hlim' : Tendsto (⇑e.symm ∘ fun t : ℝ ↦
        fun i : Fin 3 ↦ Real.exp (![(-1 : ℝ), -1, -2] i * t) * x i) atTop (𝓝 (e.symm 0)) :=
      (e.symm.continuous.tendsto 0).comp (tendsto_pi_nhds.mpr hlim_coord)
    rw [map_zero] at hlim'
    exact hlim'.congr fun _ ↦ rfl
  refine ⟨0, Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr ?_)⟩
  · rw [Flow.mem_omegaLimitPt_iff_mapClusterPt] at hy
    exact mem_singleton_iff.mpr
      (eq_of_nhds_neBot (Filter.NeBot.mono hy (inf_le_inf_left _ hlim)))
  · exact Flow.mem_omegaLimitPt_iff_mapClusterPt.mpr hlim.mapClusterPt

/-- The singleton-$\omega$-limit locus of `rankTwoLinearConeFlow` is nonempty. -/
theorem nonempty_singletonOmegaSet_rankTwoLinearConeFlow :
    (singletonOmegaSet rankTwoLinearConeFlow).Nonempty := by
  rw [singletonOmegaSet_rankTwoLinearConeFlow]
  exact univ_nonempty

/-- Both `pseudoOrderedSet` and `singletonOmegaSet` are simultaneously inhabited for
`rankTwoLinearConeFlow`. -/
theorem nonempty_pseudoOrderedSet_inter_singletonOmegaSet_rankTwoLinearConeFlow :
    (pseudoOrderedSet (quadraticCone (Matrix.diagonal ![-1, -1, 1])) rankTwoLinearConeFlow ∩
      singletonOmegaSet rankTwoLinearConeFlow).Nonempty := by
  rw [singletonOmegaSet_rankTwoLinearConeFlow, inter_univ]
  exact nonempty_pseudoOrderedSet_rankTwoLinearConeFlow

end RankTwoWitness

end Dynamics
