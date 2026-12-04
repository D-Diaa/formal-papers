module

public import PaperLib.Dynamics.HighRankCone.ExponentialSeparation
public import PaperLib.Dynamics.HighRankCone.MonotoneFlow
public import PaperLib.Dynamics.Flow.HighRankCone.Pillars

import TauCeti.Dynamics.Flow.Variational

/-!
# Smooth Flow Orbit Velocity, Restriction of Exponential Separations, and Ordering Dichotomy

This module develops the standard Lean axioms analytical, bundle-restriction, and $\omega$-limit
compactness
infrastructure for $C^1$ and cone-monotone flows, and deduces the high-rank cone ordering dichotomy
for smooth flows satisfying the high-rank cone hypothesis:

1. **Instantaneous orbit velocity of $C^1$ flows (`PaperLib.Flow.orbitVelocity`)**:
   derivative characterization along trajectories (`PaperLib.Flow.hasDerivAt_orbitVelocity_zero`,
   `PaperLib.Flow.hasDerivAt_orbitVelocity`), continuity (`PaperLib.Flow.continuous_orbitVelocity`),
   linearized flow equivariance $D_x \Phi_t(v_x) = v_{\Phi_t(x)}$
   (`PaperLib.Flow.fderiv_orbitVelocity`), stationary-point vanishing equivalence
   $v_x = 0 \iff x \in \mathrm{Fix}(\Phi)$ (`PaperLib.Flow.orbitVelocity_eq_zero_iff`),
   and $\omega$-limit inclusion $\omega(z) \subseteq \mathrm{Fix}(\Phi)$ when $\|v_{\Phi_t(z)}\| \to
   0$ (`PaperLib.Flow.omegaLimitPt_subset_stationarySet_of_tendsto_orbitVelocity_norm_zero`).
2. **Restriction of $k$-exponential separations (`PaperLib.Dynamics.KExpSeparation.restrict`)**:
   pullback of a $k$-exponential separation along an inclusion $K' \subseteq K$, preserving
   $k$-Lyapunov exponents, Lyapunov regularity, and association with a cone $C$.
3. **Compactness and cone-ordered $\omega$-limit extraction**:
   compactness and sub-orbit inheritance for $\omega$-limit sets of bounded forward orbits
   (`PaperLib.Dynamics.isCompact_omegaLimitPt_of_isBounded_posOrbit`,
   `PaperLib.Dynamics.isBounded_posOrbit_of_mem_omegaLimitPt`,
   `PaperLib.Dynamics.omegaLimitPt_subset_of_mem_omegaLimitPt`), separated cone-ordered
   $\omega$-limit pairs from persistent forward-orbit separation
   (`PaperLib.Dynamics.exists_omegaLimitPt_coneOrdered_of_frequently_norm_sub_ge`), and
   cluster-point extraction under $\omega$-compactness
   (`PaperLib.Dynamics.exists_omegaLimitPt_cluster_coneOrdered`).
4. **High-rank cone ordering dichotomy**:
   `mem_pseudoOrderedSet_union_singletonOmegaSet_or_exists_omegaLimitPt_coneOrdered` and
   `mem_pseudoOrderedSet_or_singletonOmegaSet_or_coneOrdered_of_isBounded`,
   together with non-degenerate rank-$2$ $\omega$-compactness verification on
   `Dynamics.rankTwoLinearConeFlow`.

## Main declarations

- `PaperLib.Flow.orbitVelocity`, `PaperLib.Flow.orbitVelocity_def`,
  `PaperLib.Flow.hasDerivAt_orbitVelocity_zero`, `PaperLib.Flow.hasDerivAt_orbitVelocity`,
  `PaperLib.Flow.continuous_orbitVelocity`, `PaperLib.Flow.fderiv_orbitVelocity`,
  `PaperLib.Flow.orbitVelocity_eq_zero_iff`,
  `PaperLib.Flow.omegaLimitPt_subset_stationarySet_of_tendsto_orbitVelocity_norm_zero`.
- `PaperLib.Dynamics.KExpSeparation.restrict`,
  `PaperLib.Dynamics.KExpSeparation.restrict_domBundle`,
  `PaperLib.Dynamics.KExpSeparation.restrict_compBundle`,
  `PaperLib.Dynamics.KExpSeparation.restrict_kLyapunovExp`,
  `PaperLib.Dynamics.KExpSeparation.restrict_isKLyapunovRegular_iff`,
  `PaperLib.Dynamics.KExpSeparation.IsAssociatedWithCone.restrict`.
- `PaperLib.Dynamics.posOrbit_subset_omegaLimitPt`,
  `PaperLib.Dynamics.omegaLimitPt_subset_of_mem_omegaLimitPt`,
  `PaperLib.Dynamics.isBounded_posOrbit_of_mem_omegaLimitPt`,
  `PaperLib.Dynamics.isCompact_omegaLimitPt_of_isBounded_posOrbit`,
  `PaperLib.Dynamics.exists_omegaLimitPt_coneOrdered_of_frequently_norm_sub_ge`,
  `PaperLib.Dynamics.exists_omegaLimitPt_cluster_coneOrdered`.
- In `PaperLib.Dynamics`:
  `mem_pseudoOrderedSet_union_singletonOmegaSet_or_exists_omegaLimitPt_coneOrdered`,
  `mem_pseudoOrderedSet_or_singletonOmegaSet_or_coneOrdered_of_isBounded`,
  `isBounded_posOrbitSet_closedBall_rankTwoLinearConeFlow`,
  `isOmegaCompactIn_closedBall_rankTwoLinearConeFlow`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff

/-! ### 1. Instantaneous Orbit Velocity of $C^1$ Flows -/

namespace PaperLib.Flow

section OrbitVelocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The instantaneous velocity $v_x = \left.\frac{d}{dt}\right|_{t=0} \Phi_t(x)$ of the orbit of
$x \in E$ under a continuous $\mathbb{R}$-flow $\Phi$. -/
@[expose] noncomputable def orbitVelocity (Φ : Flow ℝ E) (x : E) : E :=
  deriv (fun t : ℝ ↦ Φ t x) 0

theorem orbitVelocity_def (Φ : Flow ℝ E) (x : E) :
    orbitVelocity Φ x = deriv (fun t : ℝ ↦ Φ t x) 0 := rfl

private lemma hasDerivAt_uncurry_orbit_zero {Φ : Flow ℝ E}
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) (x : E) :
    HasDerivAt (fun t : ℝ ↦ Φ t x)
      (fderiv ℝ (Function.uncurry Φ) (0, x) (1, 0)) 0 := by
  have hdf : HasFDerivAt (Function.uncurry Φ)
      (fderiv ℝ (Function.uncurry Φ) (0, x)) (0, x) :=
    (hΦ.differentiable one_ne_zero (0, x)).hasFDerivAt
  have hg : HasDerivAt (fun t : ℝ ↦ (t, x)) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
  exact hdf.comp_hasDerivAt 0 hg

/-- For a jointly $C^1$ flow $\Phi$, the orbit $t \mapsto \Phi_t(x)$ is differentiable at $t = 0$
with derivative `orbitVelocity Φ x`. -/
theorem hasDerivAt_orbitVelocity_zero {Φ : Flow ℝ E}
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) (x : E) :
    HasDerivAt (fun t : ℝ ↦ Φ t x) (orbitVelocity Φ x) 0 := by
  rw [orbitVelocity_def]
  exact (hasDerivAt_uncurry_orbit_zero hΦ x).differentiableAt.hasDerivAt

/-- For a jointly $C^1$ flow $\Phi$, the orbit $t \mapsto \Phi_t(x)$ has derivative
`orbitVelocity Φ (Φ t₀ x)` at every time $t_0 \in \mathbb{R}$. -/
theorem hasDerivAt_orbitVelocity {Φ : Flow ℝ E}
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) (x : E) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Φ t x) (orbitVelocity Φ (Φ t₀ x)) t₀ := by
  have h0 : HasDerivAt (fun s : ℝ ↦ Φ s (Φ t₀ x)) (orbitVelocity Φ (Φ t₀ x)) (t₀ - t₀) := by
    rw [sub_self]
    exact hasDerivAt_orbitVelocity_zero hΦ (Φ t₀ x)
  refine (h0.comp_sub_const t₀ t₀).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [← Φ.map_add, sub_add_cancel]

/-- For a jointly $C^1$ flow $\Phi$, the instantaneous velocity field `Φ.orbitVelocity` is
continuous on $E$. -/
@[fun_prop]
theorem continuous_orbitVelocity {Φ : Flow ℝ E}
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) :
    Continuous (orbitVelocity Φ) := by
  have heq : orbitVelocity Φ = fun x : E ↦ fderiv ℝ (Function.uncurry Φ) (0, x) (1, 0) :=
    funext fun x ↦ (hasDerivAt_orbitVelocity_zero hΦ x).unique
      (hasDerivAt_uncurry_orbit_zero hΦ x)
  rw [heq]
  exact ((hΦ.continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const

/-- Linearized equivariance of the orbit velocity field: for a jointly $C^1$ flow $\Phi$,
$D_x \Phi_t(v_x) = v_{\Phi_t(x)}$ for all $t \in \mathbb{R}$ and $x \in E$. -/
theorem fderiv_orbitVelocity {Φ : Flow ℝ E}
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) (t : ℝ) (x : E) :
    fderiv ℝ (Φ t) x (orbitVelocity Φ x) = orbitVelocity Φ (Φ t x) := by
  have ht : DifferentiableAt ℝ (Φ t) x :=
    (hΦ.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable one_ne_zero x
  exact Φ.fderiv_apply_of_hasDerivAt (hasDerivAt_orbitVelocity_zero hΦ x)
    (hasDerivAt_orbitVelocity_zero hΦ (Φ t x)) ht

/-- For a jointly $C^1$ flow $\Phi$, the orbit velocity at $x \in E$ vanishes if and only if $x$ is
a stationary point of $\Phi$. -/
theorem orbitVelocity_eq_zero_iff {Φ : Flow ℝ E}
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) {x : E} :
    orbitVelocity Φ x = 0 ↔ Φ.IsStationaryPt x := by
  constructor
  · intro hv
    rw [Flow.isStationaryPt_iff]
    have hderiv_zero : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ Φ t x) 0 s := fun s ↦ by
      have hvel : orbitVelocity Φ (Φ s x) = 0 := by
        rw [← fderiv_orbitVelocity hΦ s x, hv, ContinuousLinearMap.map_zero]
      simpa [hvel] using hasDerivAt_orbitVelocity hΦ x s
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (hderiv_zero s).differentiableAt) (fun s ↦ (hderiv_zero s).deriv)
    intro t
    exact (hconst t 0).trans (Φ.map_zero_apply x)
  · intro hstat
    rw [orbitVelocity_def, show (fun t : ℝ ↦ Φ t x) = fun _ : ℝ ↦ x from funext hstat,
      deriv_const]

/-- If the orbit velocity along the forward trajectory of $z \in E$ under a jointly $C^1$ flow
$\Phi$ tends to zero in norm as $t \to \infty$, then every $\omega$-limit point of $z$ is a
stationary point of $\Phi$. -/
theorem omegaLimitPt_subset_stationarySet_of_tendsto_orbitVelocity_norm_zero {Φ : Flow ℝ E}
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) {z : E}
    (htend : Tendsto (fun t : ℝ ↦ ‖orbitVelocity Φ (Φ t z)‖) atTop (𝓝 0)) :
    Φ.omegaLimitPt z ⊆ Φ.stationarySet := by
  intro w hw
  rw [Flow.mem_omegaLimitPt_iff_mapClusterPt] at hw
  have hne : (𝓝 w ⊓ map (fun t : ℝ ↦ Φ t z) atTop).NeBot := hw
  have hcont : Continuous (fun y : E ↦ ‖orbitVelocity Φ y‖) :=
    (continuous_orbitVelocity hΦ).norm
  have h1 : Tendsto (fun y : E ↦ ‖orbitVelocity Φ y‖)
      (𝓝 w ⊓ map (fun t : ℝ ↦ Φ t z) atTop) (𝓝 ‖orbitVelocity Φ w‖) :=
    (hcont.tendsto w).mono_left inf_le_left
  have hmap : Tendsto (fun y : E ↦ ‖orbitVelocity Φ y‖)
      (map (fun t : ℝ ↦ Φ t z) atTop) (𝓝 0) :=
    tendsto_map'_iff.mpr htend
  have h2 : Tendsto (fun y : E ↦ ‖orbitVelocity Φ y‖)
      (𝓝 w ⊓ map (fun t : ℝ ↦ Φ t z) atTop) (𝓝 0) :=
    hmap.mono_left inf_le_right
  have hnorm_zero : ‖orbitVelocity Φ w‖ = 0 := tendsto_nhds_unique h1 h2
  exact Φ.mem_stationarySet_iff.mpr
    ((orbitVelocity_eq_zero_iff hΦ).mp (norm_eq_zero.mp hnorm_zero))

end OrbitVelocity

end PaperLib.Flow

/-! ### 2. Restriction of $k$-Exponential Separations -/

open Dynamics

namespace PaperLib.Dynamics

namespace KExpSeparation

section Restrict

variable {k n : ℕ} {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
  {K : Set (EuclideanSpace ℝ (Fin n))}

/-- Restriction of a $k$-exponential separation $S$ along $K$ to a subset $K' \subseteq K$. -/
@[expose] noncomputable def restrict (S : KExpSeparation k n Φ K)
    {K' : Set (EuclideanSpace ℝ (Fin n))} (hK' : K' ⊆ K) :
    KExpSeparation k n Φ K' where
  domBundle := S.domBundle ∘ Set.inclusion hK'
  compBundle := S.compBundle ∘ Set.inclusion hK'
  rank_pos := S.rank_pos
  rank_le := S.rank_le
  continuous_domBundle := S.continuous_domBundle.comp (continuous_inclusion hK')
  continuous_compBundle := S.continuous_compBundle.comp (continuous_inclusion hK')
  isCompl z := S.isCompl (Set.inclusion hK' z)
  map_domBundle z _ ht hz' := S.map_domBundle (Set.inclusion hK' z) ht (hK' hz')
  map_compBundle_le z _ ht hz' := S.map_compBundle_le (Set.inclusion hK' z) ht (hK' hz')
  exists_exp_domination :=
    let ⟨M, hM, γ, hγ, hdom⟩ := S.exists_exp_domination
    ⟨M, hM, γ, hγ, fun z _ hw hwn _ hv hvn _ ht ↦ hdom (Set.inclusion hK' z) hw hwn hv hvn ht⟩

@[simp, grind =]
theorem restrict_domBundle (S : KExpSeparation k n Φ K)
    {K' : Set (EuclideanSpace ℝ (Fin n))} (hK' : K' ⊆ K) (z : K') :
    (restrict S hK').domBundle z = S.domBundle ⟨z.1, hK' z.2⟩ := rfl

@[simp, grind =]
theorem restrict_compBundle (S : KExpSeparation k n Φ K)
    {K' : Set (EuclideanSpace ℝ (Fin n))} (hK' : K' ⊆ K) (z : K') :
    (restrict S hK').compBundle z = S.compBundle ⟨z.1, hK' z.2⟩ := rfl

@[simp, grind =]
theorem restrict_kLyapunovExp (S : KExpSeparation k n Φ K)
    {K' : Set (EuclideanSpace ℝ (Fin n))} (hK' : K' ⊆ K) (z : K') :
    (restrict S hK').kLyapunovExp z = S.kLyapunovExp ⟨z.1, hK' z.2⟩ := rfl

@[simp, grind =]
theorem restrict_isKLyapunovRegular_iff (S : KExpSeparation k n Φ K)
    {K' : Set (EuclideanSpace ℝ (Fin n))} (hK' : K' ⊆ K) (z : K') :
    (restrict S hK').IsKLyapunovRegular z ↔ S.IsKLyapunovRegular ⟨z.1, hK' z.2⟩ := Iff.rfl

/-- Restriction of a cone-associated $k$-exponential separation remains associated with the same
cone $C$. -/
theorem IsAssociatedWithCone.restrict {S : KExpSeparation k n Φ K}
    {C K' : Set (EuclideanSpace ℝ (Fin n))} (hSC : S.IsAssociatedWithCone C) (hK' : K' ⊆ K) :
    (restrict S hK').IsAssociatedWithCone C :=
  fun z ↦ hSC ⟨z.1, hK' z.2⟩

end Restrict

end KExpSeparation

/-! ### 3. Compactness and Cone-Ordered $\omega$-Limit Extraction -/

section OmegaLimitTopological

variable {X : Type*} [TopologicalSpace X] {Φ : Flow ℝ X}

/-- For every $\omega$-limit point $z \in \omega(x)$, the forward orbit $\mathcal{O}^+(z)$ is
contained in $\omega(x)$. -/
theorem posOrbit_subset_omegaLimitPt {x z : X} (hz : z ∈ Φ.omegaLimitPt x) :
    Φ.posOrbit z ⊆ Φ.omegaLimitPt x := by
  intro y hy
  obtain ⟨t, -, rfl⟩ := Φ.mem_posOrbit_iff.mp hy
  exact Φ.isInvariant_omegaLimitPt x t hz

/-- For every $\omega$-limit point $z \in \omega(x)$, $\omega(z) \subseteq \omega(x)$. -/
theorem omegaLimitPt_subset_of_mem_omegaLimitPt {x z : X} (hz : z ∈ Φ.omegaLimitPt x) :
    Φ.omegaLimitPt z ⊆ Φ.omegaLimitPt x :=
  (Φ.omegaLimitPt_subset_closure_posOrbit z).trans
    ((closure_mono (posOrbit_subset_omegaLimitPt hz)).trans
      (Φ.isClosed_omegaLimitPt x).closure_eq.subset)

end OmegaLimitTopological

section OmegaLimitMetric

/-- If $\mathcal{O}^+(x)$ is bounded and $z \in \omega(x)$, then $\mathcal{O}^+(z)$ is bounded. -/
theorem isBounded_posOrbit_of_mem_omegaLimitPt {X : Type*} [PseudoMetricSpace X] {Φ : Flow ℝ X}
    {x z : X} (hbdd : Bornology.IsBounded (Φ.posOrbit x)) (hz : z ∈ Φ.omegaLimitPt x) :
    Bornology.IsBounded (Φ.posOrbit z) :=
  hbdd.closure.subset
    ((posOrbit_subset_omegaLimitPt hz).trans (Φ.omegaLimitPt_subset_closure_posOrbit x))

/-- On a proper metric space, every bounded forward orbit $\mathcal{O}^+(x)$ has a compact
$\omega$-limit set $\omega(x)$. -/
theorem isCompact_omegaLimitPt_of_isBounded_posOrbit {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] {Φ : Flow ℝ X} {x : X}
    (hbdd : Bornology.IsBounded (Φ.posOrbit x)) :
    IsCompact (Φ.omegaLimitPt x) :=
  hbdd.isCompact_closure.of_isClosed_subset (Φ.isClosed_omegaLimitPt x)
    (Φ.omegaLimitPt_subset_closure_posOrbit x)

end OmegaLimitMetric

section ConeOrderedOmegaExtraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- If $\mathcal{O}^+(x)$ and $\mathcal{O}^+(y)$ are bounded, $\Phi$ is monotone with respect to a
$k$-cone $C$, $y \sim_C x$, and $\|\Phi_t(y) - \Phi_t(x)\| \ge \delta$ along arbitrarily large
times $t$, then there exist $p \in \omega(x)$ and $q \in \omega(y)$ satisfying $\|p - q\| \ge
\delta$ and $p \sim_C q$. -/
theorem exists_omegaLimitPt_coneOrdered_of_frequently_norm_sub_ge
    {k : ℕ} {C : Set E} {Φ : Flow ℝ E} {x y : E} {δ : ℝ}
    (hx_bdd : Bornology.IsBounded (Φ.posOrbit x))
    (hy_bdd : Bornology.IsBounded (Φ.posOrbit y))
    (hC : IsKCone k C) (hmono : IsConeMonotone C Φ) (hord : ConeOrdered C y x)
    (hfreq : ∀ T : ℝ, ∃ t ≥ T, δ ≤ ‖Φ t y - Φ t x‖) :
    ∃ p ∈ Φ.omegaLimitPt x, ∃ q ∈ Φ.omegaLimitPt y, δ ≤ ‖p - q‖ ∧ ConeOrdered C p q := by
  choose t ht_ge hnorm using fun j : ℕ ↦ hfreq (max 0 (j : ℝ))
  have ht0 : ∀ j : ℕ, 0 ≤ t j := fun j ↦ (le_max_left 0 (j : ℝ)).trans (ht_ge j)
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun j ↦ (le_max_right 0 (j : ℝ)).trans (ht_ge j))
      tendsto_natCast_atTop_atTop
  obtain ⟨p, -, φ₁, hφ₁, hp_lim⟩ := hx_bdd.isCompact_closure.tendsto_subseq
    fun j : ℕ ↦ subset_closure (Φ.apply_mem_posOrbit (ht0 j))
  obtain ⟨q, -, φ₂, hφ₂, hq_lim⟩ := hy_bdd.isCompact_closure.tendsto_subseq
    fun r : ℕ ↦ subset_closure (Φ.apply_mem_posOrbit (ht0 (φ₁ r)))
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hp_sub : Tendsto (fun r : ℕ ↦ Φ (t (ψ r)) x) atTop (𝓝 p) :=
    hp_lim.comp hφ₂.tendsto_atTop
  have ht_sub : Tendsto (fun r : ℕ ↦ t (ψ r)) atTop atTop :=
    ht_top.comp hψ.tendsto_atTop
  have hdiff_lim : Tendsto (fun r : ℕ ↦ Φ (t (ψ r)) x - Φ (t (ψ r)) y) atTop (𝓝 (p - q)) :=
    hp_sub.sub hq_lim
  refine ⟨p, (Φ.mem_omegaLimitPt_iff_exists_seq).mpr ⟨fun r ↦ t (ψ r), ht_sub, hp_sub⟩,
    q, (Φ.mem_omegaLimitPt_iff_exists_seq).mpr ⟨fun r ↦ t (ψ r), ht_sub, hq_lim⟩, ?_, ?_⟩
  · refine ge_of_tendsto' (continuous_norm.tendsto _ |>.comp hdiff_lim) fun r ↦ ?_
    dsimp only [Function.comp_def]
    rw [norm_sub_rev]
    exact hnorm (ψ r)
  · rw [coneOrdered_iff]
    refine hC.isClosed.mem_of_tendsto hdiff_lim (Eventually.of_forall fun r ↦ ?_)
    exact coneOrdered_iff.mp ((hC.coneOrdered_comm).mp (hmono hord (ht0 (ψ r))))

/-- Under $\omega$-compactness of $\Phi$ in $D$, if a sequence $(u_m)_{m \in \mathbb{N}}$ in $D$
admits uniformly $\delta$-separated ($\delta > 0$), $C$-ordered pairs $p_m \in \omega(x)$ and
$q_m \in \omega(u_m)$ for $x \in D$, then passing to a convergent subsequence yields $p \in
\omega(x)$ and $q \in \bigcap_{N \in \mathbb{N}} \overline{\bigcup_{m \ge N} \omega(u_m)}$ with
$p \neq q$ and $p \sim_C q$. -/
theorem exists_omegaLimitPt_cluster_coneOrdered
    {k : ℕ} {C D : Set E} {Φ : Flow ℝ E} {x : E} {u : ℕ → E} {δ : ℝ}
    (hC : IsKCone k C) (hD : IsOmegaCompactIn Φ D) (hxD : x ∈ D)
    (hu : ∀ m : ℕ, u m ∈ D) (hδ : 0 < δ)
    (hseq : ∀ m : ℕ,
      ∃ p ∈ Φ.omegaLimitPt x, ∃ q ∈ Φ.omegaLimitPt (u m), δ ≤ ‖p - q‖ ∧ ConeOrdered C p q) :
    ∃ p ∈ Φ.omegaLimitPt x,
      ∃ q ∈ ⋂ N : ℕ, closure (⋃ m ≥ N, Φ.omegaLimitPt (u m)),
        p ≠ q ∧ ConeOrdered C p q := by
  choose pm hpm qm hqm hnorm hord using hseq
  have hK_cpt : IsCompact (Φ.omegaLimitPt x) :=
    isCompact_omegaLimitPt_of_isBounded_posOrbit (hD.isBounded_posOrbit hxD)
  obtain ⟨p, hp_om, φ₁, hφ₁, hp_lim⟩ := hK_cpt.tendsto_subseq hpm
  obtain ⟨q, -, φ₂, hφ₂, hq_lim⟩ :=
    hD.isBounded_biUnion_omegaLimitPt.isCompact_closure.tendsto_subseq
      fun r : ℕ ↦ subset_closure (mem_biUnion (hu (φ₁ r)) (hqm (φ₁ r)))
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hp_sub : Tendsto (fun r : ℕ ↦ pm (ψ r)) atTop (𝓝 p) :=
    hp_lim.comp hφ₂.tendsto_atTop
  have hdiff_lim : Tendsto (fun r : ℕ ↦ pm (ψ r) - qm (ψ r)) atTop (𝓝 (p - q)) :=
    hp_sub.sub hq_lim
  refine ⟨p, hp_om, q, mem_iInter.mpr fun N ↦ ?_, ?_, ?_⟩
  · refine isClosed_closure.mem_of_tendsto hq_lim ?_
    filter_upwards [eventually_ge_atTop N] with r hr
    exact subset_closure (mem_iUnion₂.mpr ⟨ψ r, (hψ.id_le N).trans (hψ.monotone hr), hqm (ψ r)⟩)
  · have hge : δ ≤ ‖p - q‖ :=
      ge_of_tendsto' (continuous_norm.tendsto _ |>.comp hdiff_lim) fun r ↦ hnorm (ψ r)
    exact sub_ne_zero.mp (norm_pos_iff.mp (hδ.trans_le hge))
  · rw [coneOrdered_iff]
    exact hC.isClosed.mem_of_tendsto hdiff_lim
      (Eventually.of_forall fun r ↦ coneOrdered_iff.mp (hord (ψ r)))

end ConeOrderedOmegaExtraction

/-! ### 4. High-Rank Cone Ordering Dichotomy -/

private lemma tendsto_orbitVelocity_norm_zero_of_limsup_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) {z : E}
    (hlim : Filter.limsup
      (fun t : ℝ ↦
        ((Real.log ‖fderiv ℝ (Φ t) z (PaperLib.Flow.orbitVelocity Φ z)‖ / t : ℝ) : EReal))
      Filter.atTop < 0) :
    Tendsto (fun t : ℝ ↦ ‖PaperLib.Flow.orbitVelocity Φ (Φ t z)‖) atTop (𝓝 0) := by
  set μ : EReal := Filter.limsup
    (fun t : ℝ ↦
      ((Real.log ‖fderiv ℝ (Φ t) z (PaperLib.Flow.orbitVelocity Φ z)‖ / t : ℝ) : EReal))
    Filter.atTop
  obtain ⟨c, hc_neg, hμc⟩ : ∃ c : ℝ, c < 0 ∧ μ < (c : EReal) := by
    have hμ_lt : μ < 0 := hlim
    induction hμ : μ with
    | bot => exact ⟨-1, by norm_num, EReal.bot_lt_coe (-1)⟩
    | coe r =>
      rw [hμ, ← EReal.coe_zero] at hμ_lt
      have hr : r < 0 := EReal.coe_lt_coe_iff.mp hμ_lt
      exact ⟨r / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top =>
      rw [hμ] at hμ_lt
      exact False.elim (not_top_lt hμ_lt)
  have hev_lt : ∀ᶠ t : ℝ in atTop,
      ((Real.log ‖fderiv ℝ (Φ t) z (PaperLib.Flow.orbitVelocity Φ z)‖ / t : ℝ) : EReal) <
        (c : EReal) :=
    eventually_lt_of_limsup_lt hμc (isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
  have hev_exp : ∀ᶠ t : ℝ in atTop, ‖PaperLib.Flow.orbitVelocity Φ (Φ t z)‖ ≤ Real.exp (c * t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_lt] with t ht hlt
    have hlt_real : Real.log ‖PaperLib.Flow.orbitVelocity Φ (Φ t z)‖ / t < c := by
      rw [← PaperLib.Flow.fderiv_orbitVelocity hΦ t z]
      exact EReal.coe_lt_coe_iff.mp hlt
    rcases eq_or_lt_of_le (norm_nonneg (PaperLib.Flow.orbitVelocity Φ (Φ t z))) with hy0 | hy_pos
    · rw [← hy0]
      exact (Real.exp_pos _).le
    · rw [← Real.exp_log hy_pos]
      exact (Real.exp_lt_exp.mpr ((div_lt_iff₀ ht).mp hlt_real)).le
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (c * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc_neg)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_exp hexp_zero

/-- **High-Rank Cone Ordering Dichotomy**: if $(k, \alpha, C, \Phi)$ satisfies the high-rank cone
hypothesis on $\mathbb{R}^n$ and $\Phi$ is $\omega$-compact in $D \subseteq \mathbb{R}^n$, then for
every $x \in D$, either $x \in Q_C(\Phi) \cup S(\Phi)$, or for every sequence $(u_m)_{m \in
\mathbb{N}}$ in $D \setminus \{x\}$ converging to $x$ with $u_m \sim_C x$, there exist $p \in
\omega(x)$ and $q \in \bigcap_{N \in \mathbb{N}} \overline{\bigcup_{m \ge N} \omega(u_m)}$ such
that $p \neq q$ and $p \sim_C q$. -/
theorem mem_pseudoOrderedSet_union_singletonOmegaSet_or_exists_omegaLimitPt_coneOrdered
    {k n : ℕ} {α : ℝ} {C D : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : SatisfiesHighRankConeHyp k α C Φ) (hD : IsOmegaCompactIn Φ D)
    {x : EuclideanSpace ℝ (Fin n)} (hxD : x ∈ D) :
    x ∈ pseudoOrderedSet C Φ ∪ singletonOmegaSet Φ ∨
      ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ m, u m ∈ D \ {x}) → Tendsto u atTop (𝓝 x) → (∀ m, ConeOrdered C (u m) x) →
        ∃ p ∈ Φ.omegaLimitPt x,
          ∃ q ∈ ⋂ N : ℕ, closure (⋃ m ≥ N, Φ.omegaLimitPt (u m)),
            p ≠ q ∧ ConeOrdered C p q := by
  have hC_solid : IsKSolid k C := hH.isKSolid
  have hC : IsKCone k C := hH.isKCone
  have hΦ : ContDiff ℝ 1 (Function.uncurry Φ) := hH.isC1AlphaFlow.contDiff
  have hsmono : IsStronglyConeMonotone C Φ := hH.isStronglyConeMonotone
  have hmono : IsConeMonotone C Φ := hH.isConeMonotone
  have hx_bdd : Bornology.IsBounded (Φ.posOrbit x) := hD.isBounded_posOrbit hxD
  set K : Set (EuclideanSpace ℝ (Fin n)) := Φ.omegaLimitPt x
  have hK_compact : IsCompact K := isCompact_omegaLimitPt_of_isBounded_posOrbit hx_bdd
  have hK_inv : IsInvariant Φ K := Φ.isInvariant_omegaLimitPt x
  have hK_ne : K.Nonempty := nonempty_omegaLimitPt_of_isBounded_posOrbit hx_bdd
  obtain ⟨S, hSC⟩ := admitsKExpSeparation_iff.mp
    (terescak_kExpSeparation hC_solid hΦ hH.hasLinearizedConeContraction hK_compact hK_inv)
  by_cases hCaseA : ∃ z : K, S.IsKLyapunovRegular z ∧ S.kLyapunovExp z ≤ 0
  · obtain ⟨z, hz_reg, hz_nonpos⟩ := hCaseA
    exact Or.inl (fww_mem_pseudoOrderedSet_union_singletonOmegaSet_of_nonpos_kLyapunovExp
      S hH hx_bdd hK_compact hK_inv Subset.rfl hSC z.2 hz_reg hz_nonpos)
  · have hreg_pos : ∀ w : K, S.IsKLyapunovRegular w → 0 < S.kLyapunovExp w :=
      fun w hw ↦ lt_of_not_ge fun hle ↦ hCaseA ⟨w, hw, hle⟩
    by_cases hCaseB : ∀ z : K, 0 < S.kLyapunovExp z
    · obtain ⟨δ, hδ_pos, hrep⟩ :=
        S.exists_pos_frequently_norm_sub_ge hΦ hK_compact hK_inv hK_ne hC_solid hSC hmono hCaseB
      refine Or.inr fun u hu_mem _ hu_ord ↦
        exists_omegaLimitPt_cluster_coneOrdered hC hD hxD (fun m ↦ (hu_mem m).1) hδ_pos fun m ↦ ?_
      have hfreq := (hrep hx_bdd Subset.rfl (hu_mem m).2 (hu_ord m)).1
      exact exists_omegaLimitPt_coneOrdered_of_frequently_norm_sub_ge
        hx_bdd (hD.isBounded_posOrbit (hu_mem m).1) hC hmono (hu_ord m) hfreq
    · obtain ⟨z, hz_le⟩ : ∃ z : K, S.kLyapunovExp z ≤ 0 := by
        by_contra hnone
        exact hCaseB fun z ↦ lt_of_not_ge fun hz ↦ hnone ⟨z, hz⟩
      have hz_nreg : ¬ S.IsKLyapunovRegular z := fun hreg ↦ hCaseA ⟨z, hreg, hz_le⟩
      have hz_nstat : ¬ Φ.IsStationaryPt z.1 :=
        fun hstat ↦ hz_nreg (S.isKLyapunovRegular_of_isStationaryPt hΦ hK_inv hstat)
      have hvz_ne : PaperLib.Flow.orbitVelocity Φ z.1 ≠ 0 :=
        fun hv0 ↦ hz_nstat ((PaperLib.Flow.orbitVelocity_eq_zero_iff hΦ).mp hv0)
      set μ : EReal := Filter.limsup
        (fun t : ℝ ↦
          ((Real.log ‖fderiv ℝ (Φ t) z.1 (PaperLib.Flow.orbitVelocity Φ z.1)‖ / t : ℝ) : EReal))
        Filter.atTop
      rcases le_or_gt (0 : EReal) μ with hμ_nonneg | hμ_neg
      · have hvz_notF : PaperLib.Flow.orbitVelocity Φ z.1 ∉ (S.compBundle z).toEuclidean :=
          S.notMem_compBundle_of_nonpos_kLyapunovExp hΦ hK_compact hK_inv hz_le hvz_ne hμ_nonneg
        obtain ⟨T₀, -, hT₀⟩ := S.eventually_fderiv_mem_interior_of_notMem_compBundle
          hΦ hK_compact hK_inv hC hSC z hvz_notF
        set T : ℝ := T₀ + 1
        obtain ⟨hT_int, hT_ne⟩ := hT₀ T (lt_add_one T₀)
        rw [PaperLib.Flow.fderiv_orbitVelocity hΦ T z.1] at hT_int hT_ne
        have hΦTz_Q : Φ T z.1 ∈ pseudoOrderedSet C Φ :=
          hC.mem_pseudoOrderedSet_of_hasDerivAt_mem_interior
            (PaperLib.Flow.hasDerivAt_orbitVelocity_zero hΦ (Φ T z.1)) hT_int hT_ne
        have hz_Q : z.1 ∈ pseudoOrderedSet C Φ :=
          (apply_mem_pseudoOrderedSet_iff hmono T z.1).mp hΦTz_Q
        exact Or.inl (Or.inl (mem_pseudoOrderedSet_of_mem_omegaLimitPt hsmono z.2 hz_Q))
      · have htend_vel :
            Tendsto (fun t : ℝ ↦ ‖PaperLib.Flow.orbitVelocity Φ (Φ t z.1)‖) atTop (𝓝 0) :=
          tendsto_orbitVelocity_norm_zero_of_limsup_neg hΦ hμ_neg
        have hωz_stat : Φ.omegaLimitPt z.1 ⊆ Φ.stationarySet :=
          PaperLib.Flow.omegaLimitPt_subset_stationarySet_of_tendsto_orbitVelocity_norm_zero
            hΦ htend_vel
        have hz_bdd : Bornology.IsBounded (Φ.posOrbit z.1) :=
          isBounded_posOrbit_of_mem_omegaLimitPt hx_bdd z.2
        set K' : Set (EuclideanSpace ℝ (Fin n)) := Φ.omegaLimitPt z.1
        have hK'_sub : K' ⊆ K := omegaLimitPt_subset_of_mem_omegaLimitPt z.2
        have hK'_compact : IsCompact K' := isCompact_omegaLimitPt_of_isBounded_posOrbit hz_bdd
        have hK'_inv : IsInvariant Φ K' := Φ.isInvariant_omegaLimitPt z.1
        have hK'_ne : K'.Nonempty := nonempty_omegaLimitPt_of_isBounded_posOrbit hz_bdd
        let S' : KExpSeparation k n Φ K' := KExpSeparation.restrict S hK'_sub
        have hS'_pos : ∀ w : K', 0 < S'.kLyapunovExp w := fun w ↦ by
          have hw_stat : Φ.IsStationaryPt w.1 := Flow.mem_stationarySet_iff.mp (hωz_stat w.2)
          have hw_reg : S.IsKLyapunovRegular ⟨w.1, hK'_sub w.2⟩ :=
            S.isKLyapunovRegular_of_isStationaryPt hΦ hK_inv hw_stat
          simpa [S'] using hreg_pos ⟨w.1, hK'_sub w.2⟩ hw_reg
        obtain ⟨δ, hδ_pos, hrep⟩ := S'.exists_pos_frequently_norm_sub_ge
          hΦ hK'_compact hK'_inv hK'_ne hC_solid
          (KExpSeparation.IsAssociatedWithCone.restrict hSC hK'_sub) hmono hS'_pos
        obtain ⟨t_raw, ht_raw_top, hx_raw_lim⟩ := (Φ.mem_omegaLimitPt_iff_exists_seq).mp z.2
        obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (ht_raw_top.eventually (eventually_ge_atTop 0))
        let tj : ℕ → ℝ := fun j ↦ t_raw (j + J₀)
        have htj_nn : ∀ j : ℕ, 0 ≤ tj j := fun j ↦ hJ₀ (j + J₀) (Nat.le_add_left J₀ j)
        have htj_top : Tendsto tj atTop atTop := ht_raw_top.comp (tendsto_add_atTop_nat J₀)
        have hxj_lim : Tendsto (fun j : ℕ ↦ Φ (tj j) x) atTop (𝓝 z.1) :=
          hx_raw_lim.comp (tendsto_add_atTop_nat J₀)
        by_cases hCollin : ∃ y ∈ D \ {x}, ConeOrdered C y x ∧
            ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun r : ℕ ↦ Φ (tj (φ r)) y) atTop (𝓝 z.1)
        · obtain ⟨y, ⟨-, hy_ne⟩, hy_ord, φ, hφ, hy_lim⟩ := hCollin
          have hz_alt : z.1 ∈ pseudoOrderedSet C Φ ∪ Φ.stationarySet :=
            hC.mem_pseudoOrderedSet_or_stationarySet_of_tendsto hsmono
              (fun hxy ↦ hy_ne (mem_singleton_iff.mpr hxy.symm)) hy_ord
              (htj_top.comp hφ.tendsto_atTop) (hxj_lim.comp hφ.tendsto_atTop) hy_lim
          rcases hz_alt with hz_Q | hz_st
          · exact Or.inl (Or.inl (mem_pseudoOrderedSet_of_mem_omegaLimitPt hsmono z.2 hz_Q))
          · exact False.elim (hz_nstat (Φ.mem_stationarySet_iff.mp hz_st))
        · refine Or.inr fun u hu_mem _ hu_ord ↦
            exists_omegaLimitPt_cluster_coneOrdered hC hD hxD (fun m ↦ (hu_mem m).1) hδ_pos
              fun m ↦ ?_
          have hum_bdd : Bornology.IsBounded (Φ.posOrbit (u m)) :=
            hD.isBounded_posOrbit (hu_mem m).1
          obtain ⟨zm, -, φ, hφ, hzm_lim⟩ := hum_bdd.isCompact_closure.tendsto_subseq
            fun j : ℕ ↦ subset_closure (Φ.apply_mem_posOrbit (htj_nn j))
          have hzm_om : zm ∈ Φ.omegaLimitPt (u m) :=
            (Φ.mem_omegaLimitPt_iff_exists_seq).mpr
              ⟨fun r ↦ tj (φ r), htj_top.comp hφ.tendsto_atTop, hzm_lim⟩
          have hzm_ne : zm ≠ z.1 := fun heq ↦
            hCollin ⟨u m, hu_mem m, hu_ord m, φ, hφ, heq ▸ hzm_lim⟩
          have hzm_ord : ConeOrdered C zm z.1 := by
            rw [coneOrdered_iff]
            refine hC.isClosed.mem_of_tendsto (hzm_lim.sub (hxj_lim.comp hφ.tendsto_atTop))
              (Eventually.of_forall fun r ↦ ?_)
            exact coneOrdered_iff.mp (hmono (hu_ord m) (htj_nn (φ r)))
          have hfreq := (hrep hz_bdd Subset.rfl hzm_ne hzm_ord).1
          obtain ⟨pm, hpm_om, qm, hqm_om, hpm_norm, hpm_ord⟩ :=
            exists_omegaLimitPt_coneOrdered_of_frequently_norm_sub_ge
              hz_bdd (isBounded_posOrbit_of_mem_omegaLimitPt hum_bdd hzm_om)
              hC hmono hzm_ord hfreq
          exact ⟨pm, hK'_sub hpm_om, qm, omegaLimitPt_subset_of_mem_omegaLimitPt hzm_om hqm_om,
            hpm_norm, hpm_ord⟩

/-- **High-Rank Cone Ordering Dichotomy for Bounded Forward Orbit Sets**: specialization of
`mem_pseudoOrderedSet_union_singletonOmegaSet_or_exists_omegaLimitPt_coneOrdered` to any
subset $D \subseteq \mathbb{R}^n$ whose forward orbit set $\mathcal{O}^+(D)$ is bounded. -/
theorem mem_pseudoOrderedSet_or_singletonOmegaSet_or_coneOrdered_of_isBounded
    {k n : ℕ} {α : ℝ} {C D : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : SatisfiesHighRankConeHyp k α C Φ) (hD : Bornology.IsBounded (Φ.posOrbitSet D))
    {x : EuclideanSpace ℝ (Fin n)} (hxD : x ∈ D) :
    x ∈ pseudoOrderedSet C Φ ∪ singletonOmegaSet Φ ∨
      ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ m, u m ∈ D \ {x}) → Tendsto u atTop (𝓝 x) → (∀ m, ConeOrdered C (u m) x) →
        ∃ p ∈ Φ.omegaLimitPt x,
          ∃ q ∈ ⋂ N : ℕ, closure (⋃ m ≥ N, Φ.omegaLimitPt (u m)),
            p ≠ q ∧ ConeOrdered C p q :=
  mem_pseudoOrderedSet_union_singletonOmegaSet_or_exists_omegaLimitPt_coneOrdered
    hH (isOmegaCompactIn_of_isBounded_posOrbitSet hD) hxD

/-! ### 5. Non-Degenerate Rank-$2$ $\omega$-Compactness Witness -/

/-- For every radius $r \ge 0$, the forward orbit set of `Metric.closedBall 0 r` under the concrete
rank-$2$ strongly monotone flow `Dynamics.rankTwoLinearConeFlow` on $\mathbb{R}^3$ is bounded. -/
theorem isBounded_posOrbitSet_closedBall_rankTwoLinearConeFlow {r : ℝ} (hr : 0 ≤ r) :
    Bornology.IsBounded (rankTwoLinearConeFlow.posOrbitSet (Metric.closedBall 0 r)) := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := r)).subset ?_
  intro y hy
  obtain ⟨x, hx, t, ht, rfl⟩ := rankTwoLinearConeFlow.mem_posOrbitSet_iff.mp hy
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  have hsq : ‖rankTwoLinearConeFlow t x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [rankTwoLinearConeFlow_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
    have hle : (![(-1 : ℝ), -1, -2] : Fin 3 → ℝ) i * t ≤ 0 := by
      have hneg : (![(-1 : ℝ), -1, -2] : Fin 3 → ℝ) i < 0 := by fin_cases i <;> norm_num
      exact mul_nonpos_of_nonpos_of_nonneg hneg.le ht
    have hexp_le : |Real.exp ((![(-1 : ℝ), -1, -2] : Fin 3 → ℝ) i * t)| ^ 2 ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp ((![(-1 : ℝ), -1, -2] : Fin 3 → ℝ) i * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr hle
      nlinarith [Real.exp_pos ((![(-1 : ℝ), -1, -2] : Fin 3 → ℝ) i * t)]
    exact mul_le_of_le_one_left (sq_nonneg _) hexp_le
  nlinarith [norm_nonneg (rankTwoLinearConeFlow t x), norm_nonneg x]

/-- For every radius $r \ge 0$, `Dynamics.rankTwoLinearConeFlow` is $\omega$-compact in
`Metric.closedBall 0 r` (jointly instantiating the hypotheses of
`mem_pseudoOrderedSet_union_singletonOmegaSet_or_exists_omegaLimitPt_coneOrdered` together
with `Dynamics.satisfiesHighRankConeHyp_rankTwoLinearConeFlow`). -/
theorem isOmegaCompactIn_closedBall_rankTwoLinearConeFlow {r : ℝ} (hr : 0 ≤ r) :
    IsOmegaCompactIn rankTwoLinearConeFlow (Metric.closedBall 0 r) :=
  isOmegaCompactIn_of_isBounded_posOrbitSet
    (isBounded_posOrbitSet_closedBall_rankTwoLinearConeFlow hr)

end PaperLib.Dynamics
