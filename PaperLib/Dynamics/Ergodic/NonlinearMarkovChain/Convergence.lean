module

public import PaperLib.Dynamics.Ergodic.NonlinearMarkovChain.Defs

/-!
# Convergence and Uniqueness for Constant-Additive Nonlinear Markov Chains

This module establishes metric unique-cluster-point convergence criteria and fixed-point and
centered-orbit convergence theorems for discrete-time nonlinear Markov chains on closed
constant-shift-invariant domains $\Omega \subseteq (X \to \mathbb{R})$ and globally on
$X \to \mathbb{R}$.

We prove that on a proper pseudometric space, any sequence with a unique cluster point and
uniformly bounded step sizes converges to that cluster point, whereas on a general locally compact
pseudometric space convergence holds when step sizes tend to zero (and fails under merely bounded
steps on $(0, 2) \subset \mathbb{R}$). For $\ell^\infty$-non-expansive coordinatewise strictly
monotone operators on a finite state space, any finite accumulation point of an orbit is a fixed
point to which the full orbit converges. Under monotonicity, coordinatewise strict monotonicity,
and constant additivity, any accumulation point of a centered orbit is its limit and an additive
eigenvector, and under nonlinear connectedness the centered limit is unique up to basepoint
re-centering.

## Main declarations

- `PaperLib.Dynamics.tendsto_of_unique_mapClusterPt_dist_le`: proper metric space convergence from
  a unique cluster point and bounded step sizes.
- `PaperLib.Dynamics.tendsto_of_unique_mapClusterPt_tendsto_dist_zero`: locally compact convergence
  from a unique cluster point when step sizes tend to zero.
- `PaperLib.Dynamics.exists_seq_unique_mapClusterPt_Ioo_not_tendsto`: counterexample on $(0, 2)$
  showing local compactness with bounded steps does not suffice without properness.
- `PaperLib.Dynamics.exists_seq_unique_mapClusterPt_real_not_tendsto`: counterexample on
  $\mathbb{R}$ showing unique cluster point without bounded steps does not imply convergence.
- `PaperLib.Dynamics.isFixedPt_of_mapClusterPt_iterateOn`,
  `PaperLib.Dynamics.tendsto_iterate_of_mapClusterPtOn`,
  `PaperLib.Dynamics.tendsto_iterate_of_mapClusterPt`: finite accumulation points of orbits are
  fixed points and attract the full orbit.
- `PaperLib.Dynamics.add_const_eq_of_isSupNonexpansiveOn`: uniqueness of the additive eigenvalue for
  constant-additive $\ell^\infty$-non-expansive operators.
- `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_of_isConstAdditiveOn`,
  `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_unique_of_isNLMCConnectedOn`,
  `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_of_isConstAdditive`,
  `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_unique_of_isNLMCConnected`: centered orbit
  convergence and uniqueness up to basepoint shift for constant-additive operators.
- `PaperLib.Dynamics.exists_finTwo_different_basepoint_limit`: witness on $\mathrm{Fin}\,2 \to
  \mathbb{R}$ showing distinct basepoints yield distinct centered limits differing by the
  basepoint offset.

## Source correspondence

- Lemma `\label{lem:nlmc-unique-cluster-convergence}`:
  `PaperLib.Dynamics.tendsto_of_unique_mapClusterPt_dist_le`,
  `PaperLib.Dynamics.tendsto_of_unique_mapClusterPt_tendsto_dist_zero`
- Remark `\label{rem:nlmc-cluster-counterexamples}`:
  `PaperLib.Dynamics.exists_seq_unique_mapClusterPt_Ioo_not_tendsto`,
  `PaperLib.Dynamics.exists_seq_unique_mapClusterPt_real_not_tendsto`
- Theorem `\label{thm:nlmc-finite-cluster-convergence}`:
  `PaperLib.Dynamics.isFixedPt_of_mapClusterPt_iterateOn`,
  `PaperLib.Dynamics.tendsto_iterate_of_mapClusterPtOn`,
  `PaperLib.Dynamics.tendsto_iterate_of_mapClusterPt`
- Theorem `\label{thm:nlmc-const-additive-convergence}`:
  `PaperLib.Dynamics.add_const_eq_of_isSupNonexpansiveOn`,
  `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_of_isConstAdditiveOn`,
  `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_unique_of_isNLMCConnectedOn`,
  `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_of_isConstAdditive`,
  `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_unique_of_isNLMCConnected`,
  `PaperLib.Dynamics.exists_finTwo_different_basepoint_limit`
-/

public section

namespace PaperLib.Dynamics

open Filter Set Metric

/-! ### Unique Cluster Point Convergence -/

section ClusterLemma

private theorem tendsto_of_unique_cluster_aux {E : Type*} [PseudoMetricSpace E]
    {u : ℕ → E} {x₀ : E} (hcluster : MapClusterPt x₀ atTop u)
    (huniq : ∀ y : E, MapClusterPt y atTop u → y = x₀)
    {ε r : ℝ} (hε : 0 < ε) (hr : IsCompact (Metric.closedBall x₀ r))
    (hfreq : ∀ N : ℕ, ∃ n ≥ N, ε ≤ dist (u n) x₀)
    (N₀ : ℕ) (hstep : ∀ k ≥ N₀, dist (u k) (u (k + 1)) ≤ r - ε) : False := by
  classical
  have hcl : ∀ N : ℕ, ∃ k ≥ N, dist (u k) x₀ < ε := fun N ↦ by
    have hb := (mapClusterPt_iff_frequently.1 hcluster)
      (Metric.ball x₀ ε) (Metric.ball_mem_nhds x₀ hε)
    rcases (Filter.frequently_atTop.1 hb) N with ⟨k, hk, hm⟩
    exact ⟨k, hk, by simpa [Metric.mem_ball] using hm⟩
  have hex_jump : ∀ N : ℕ, ∃ m ≥ max N N₀, ε ≤ dist (u m) x₀ ∧ dist (u m) x₀ ≤ r := fun N ↦ by
    rcases hfreq (max N N₀) with ⟨n, hn, hdn⟩
    have hlt := hcl n
    let k₀ : ℕ := Nat.find hlt
    have hk₀ : k₀ ≥ n ∧ dist (u k₀) x₀ < ε := Nat.find_spec hlt
    have hk₀_gt : n < k₀ := lt_of_le_of_ne hk₀.1 fun heq ↦ by rw [← heq] at hk₀; linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₀ ≠ 0)
    have hm_ge : n ≤ m := by omega
    have hm_not := Nat.find_min hlt (by omega : m < k₀)
    have hm_eps : ε ≤ dist (u m) x₀ := by_contra fun hltm ↦ hm_not ⟨hm_ge, not_le.1 hltm⟩
    have hm_r : dist (u m) x₀ ≤ r := by
      have htri := dist_triangle (u m) (u (m + 1)) x₀
      have hsm := hstep m ((le_max_right N N₀).trans (hn.trans hm_ge))
      have hk₀_d : dist (u (m + 1)) x₀ < ε := by
        rw [← Nat.succ_eq_add_one, ← hm_eq]; exact hk₀.2
      linarith
    exact ⟨m, hn.trans hm_ge, hm_eps, hm_r⟩
  choose m hm_ge hm_eps hm_r using hex_jump
  rcases hr.tendsto_subseq (fun N ↦ Metric.mem_closedBall.2 (hm_r N)) with ⟨y, _, φ, hφ, hφ_tend⟩
  have hy_cl : MapClusterPt y atTop u := by
    rw [mapClusterPt_iff_frequently]; intro s hs; rw [Filter.frequently_atTop]; intro N
    rcases ((hφ_tend.eventually hs).and
      (hφ.tendsto_atTop.eventually (eventually_ge_atTop N))).exists with ⟨j, hjs, hjN⟩
    exact ⟨m (φ j), (hjN.trans (le_max_left _ _)).trans (hm_ge (φ j)), hjs⟩
  obtain rfl : y = x₀ := huniq y hy_cl
  rcases (Metric.tendsto_atTop.1 hφ_tend) ε hε with ⟨j, hj⟩
  have hj' : dist (u (m (φ j))) y < ε := hj j le_rfl
  linarith [hm_eps (φ j)]

/-- On a proper pseudometric space `E`, a sequence with unique cluster point `x₀` and bounded
steps `dist (u k) (u (k + 1)) ≤ C` converges to `x₀`. -/
theorem tendsto_of_unique_mapClusterPt_dist_le {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {u : ℕ → E} {x₀ : E} (hcluster : MapClusterPt x₀ atTop u)
    (huniq : ∀ y : E, MapClusterPt y atTop u → y = x₀)
    {C : ℝ} (hstep : ∀ k : ℕ, dist (u k) (u (k + 1)) ≤ C) :
    Tendsto u atTop (nhds x₀) := by
  rw [Metric.tendsto_atTop]; by_contra hnot; push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  exact tendsto_of_unique_cluster_aux hcluster huniq hε (isCompact_closedBall x₀ (ε + C))
    hfreq 0 (fun k _ ↦ by linarith [hstep k])

/-- On a locally compact pseudometric space `E`, if `u` has unique cluster point `x₀` and
`dist (u k) (u (k + 1)) → 0`, then `u → x₀`. -/
theorem tendsto_of_unique_mapClusterPt_tendsto_dist_zero {E : Type*} [PseudoMetricSpace E]
    [LocallyCompactSpace E] {u : ℕ → E} {x₀ : E} (hcluster : MapClusterPt x₀ atTop u)
    (huniq : ∀ y : E, MapClusterPt y atTop u → y = x₀)
    (hstep : Tendsto (fun k ↦ dist (u k) (u (k + 1))) atTop (nhds 0)) :
    Tendsto u atTop (nhds x₀) := by
  obtain ⟨K, hK_comp, hK_mem⟩ := exists_compact_mem_nhds x₀
  rcases Metric.mem_nhds_iff.1 hK_mem with ⟨r, hrpos, hrsub⟩
  have hrcomp := hK_comp.of_isClosed_subset isClosed_closedBall
    ((Metric.closedBall_subset_ball (half_lt_self hrpos)).trans hrsub)
  rw [Metric.tendsto_atTop]; by_contra hnot; push Not at hnot
  rcases hnot with ⟨ε₀, hε₀, hfreq₀⟩
  rcases Filter.eventually_atTop.1 (hstep (Iio_mem_nhds (by positivity : 0 < r / 4))) with
    ⟨N₀, hN₀⟩
  exact tendsto_of_unique_cluster_aux hcluster huniq (lt_min hε₀ (by positivity : 0 < r / 4)) hrcomp
    (fun N ↦ let ⟨n, hn, hdn⟩ := hfreq₀ N; ⟨n, hn, (min_le_left _ _).trans hdn⟩) N₀
    (fun k hk ↦ by
      have hk' : dist (u k) (u (k + 1)) < r / 4 := hN₀ k hk
      linarith [min_le_right ε₀ (r / 4)])

/-- On the locally compact non-proper metric space `Set.Ioo (0 : ℝ) 2`, the sequence
`x_{2k} = 1`, `x_{2k+1} = 1 / (k + 2)` has unique cluster point `1` and bounded steps `≤ 1`, yet
diverges. -/
theorem exists_seq_unique_mapClusterPt_Ioo_not_tendsto :
    ∃ (u : ℕ → Set.Ioo (0 : ℝ) 2) (x₀ : Set.Ioo (0 : ℝ) 2),
      LocallyCompactSpace (Set.Ioo (0 : ℝ) 2) ∧ MapClusterPt x₀ atTop u ∧
      (∀ y : Set.Ioo (0 : ℝ) 2, MapClusterPt y atTop u → y = x₀) ∧
      (∀ k : ℕ, dist (u k) (u (k + 1)) ≤ 1) ∧
      ¬ ∃ z : Set.Ioo (0 : ℝ) 2, Tendsto u atTop (nhds z) := by
  let x₀ : Set.Ioo (0 : ℝ) 2 := ⟨1, by norm_num, by norm_num⟩
  let u : ℕ → Set.Ioo (0 : ℝ) 2 := fun n ↦
    if Even n then x₀ else ⟨1 / ((n / 2 : ℕ) + 2 : ℝ), by positivity, by
      have : (2 : ℝ) ≤ ((n / 2 : ℕ) + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 2 (n / 2)
      linarith [one_div_le_one_div_of_le (by norm_num) this]⟩
  refine ⟨u, x₀, isOpen_Ioo.locallyCompactSpace, ?_, ?_, ?_, ?_⟩
  · rw [mapClusterPt_iff_frequently]; intro s hs; rw [Filter.frequently_atTop]; intro N
    have hev : Even (2 * N) := ⟨N, by ring⟩
    exact ⟨2 * N, by omega, by simp only [u, hev, ↓reduceIte]; exact mem_of_mem_nhds hs⟩
  · intro y hy
    have hy_sub : MapClusterPt (y : ℝ) atTop (fun n ↦ (u n : ℝ)) :=
      hy.continuousAt_comp continuous_subtype_val.continuousAt
    have hy_cases : (y : ℝ) = 1 ∨ (y : ℝ) = 0 := by
      by_contra hne; push Not at hne
      let δ := min (|(y : ℝ) - 1| / 2) (|(y : ℝ) - 0| / 2)
      have hδ : 0 < δ := lt_min (half_pos (abs_pos.2 (sub_ne_zero.2 hne.1)))
        (half_pos (abs_pos.2 (sub_ne_zero.2 hne.2)))
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
      rcases (Filter.frequently_atTop.1 ((mapClusterPt_iff_frequently.1 hy_sub) _
        (Metric.ball_mem_nhds (y : ℝ) hδ))) (2 * K + 1) with ⟨n, hn, hm⟩
      rw [Metric.mem_ball, Real.dist_eq] at hm
      by_cases hev : Even n
      · simp only [u, hev, ↓reduceIte, x₀] at hm; rw [abs_sub_comm] at hm
        linarith [min_le_left (|(y : ℝ) - 1| / 2) (|(y : ℝ) - 0| / 2)]
      · simp only [u, hev, ↓reduceIte] at hm
        have hle1 : (1 : ℝ) / ((n / 2 : ℕ) + 2 : ℝ) ≤ 1 / (K + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (by omega : K + 1 ≤ n / 2 + 2))
        have hy0 : |(y : ℝ) - 0| = (y : ℝ) := by rw [sub_zero, abs_of_pos y.2.1]
        linarith [(abs_lt.1 hm).1, hle1.trans_lt hK,
          min_le_right (|(y : ℝ) - 1| / 2) (|(y : ℝ) - 0| / 2)]
    rcases hy_cases with h1 | h0
    · exact Subtype.ext h1
    · exfalso; linarith [y.2.1]
  · intro k; change |(u k : ℝ) - (u (k + 1) : ℝ)| ≤ 1
    have hr : ∀ n : ℕ, 0 ≤ (u n : ℝ) ∧ (u n : ℝ) ≤ 1 := fun n ↦ by
      by_cases hev : Even n
      · simp [u, hev, x₀]
      · simp only [u, hev, ↓reduceIte]
        have h1 : (1 : ℝ) ≤ ((n / 2 : ℕ) + 2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2 + 2)
        exact ⟨by positivity, div_le_one_of_le₀ h1 (by positivity)⟩
    rcases hr k with ⟨_, hk1⟩; rcases hr (k + 1) with ⟨_, hk'1⟩
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · rintro ⟨z, hz⟩
    have hzs := continuous_subtype_val.continuousAt.tendsto.comp hz
    have hm2 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b, fun k hk ↦ by omega⟩
    have hm21 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b, fun k hk ↦ by omega⟩
    have hz1 : (z : ℝ) = 1 := tendsto_nhds_unique (hzs.comp hm2) (by
      have heq : ((Subtype.val ∘ u) ∘ fun k ↦ 2 * k) = fun _ ↦ (1 : ℝ) := by
        ext k; have hev : Even (2 * k) := ⟨k, by ring⟩; simp [u, hev, x₀]
      rw [heq]; exact tendsto_const_nhds)
    have hz0 : (z : ℝ) = 0 := tendsto_nhds_unique (hzs.comp hm21) (by
      have heq : ((Subtype.val ∘ u) ∘ fun k ↦ 2 * k + 1) =
          fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2) := by
        ext k; have ho : ¬ Even (2 * k + 1) := by rintro ⟨m, hm⟩; omega
        have hd : (2 * k + 1) / 2 = k := by omega
        simp [u, ho, hd]
      rw [heq]
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    linarith

/-- On `ℝ`, the sequence `x_{2k} = k`, `x_{2k+1} = 0` has unique cluster point `0` and diverges
because its step sizes are unbounded. -/
theorem exists_seq_unique_mapClusterPt_real_not_tendsto :
    ∃ u : ℕ → ℝ, MapClusterPt (0 : ℝ) atTop u ∧
      (∀ y : ℝ, MapClusterPt y atTop u → y = 0) ∧
      ¬ ∃ z : ℝ, Tendsto u atTop (nhds z) := by
  let u : ℕ → ℝ := fun n ↦ if Even n then ((n / 2 : ℕ) : ℝ) else 0
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [mapClusterPt_iff_frequently]; intro s hs; rw [Filter.frequently_atTop]; intro N
    have ho : ¬ Even (2 * N + 1) := by rintro ⟨m, hm⟩; omega
    exact ⟨2 * N + 1, by omega, by simp only [u, ho, ↓reduceIte]; exact mem_of_mem_nhds hs⟩
  · intro y hy; by_contra hy0; obtain ⟨K, hK⟩ := exists_nat_gt (2 * |y|)
    rcases (Filter.frequently_atTop.1 ((mapClusterPt_iff_frequently.1 hy) _
      (Metric.ball_mem_nhds y (half_pos (abs_pos.2 hy0))))) (2 * K) with ⟨n, hn, hm⟩
    rw [Metric.mem_ball, Real.dist_eq] at hm
    by_cases hev : Even n
    · simp only [u, hev, ↓reduceIte] at hm
      have hK' : (K : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ n / 2)
      linarith [(abs_lt.1 hm).2, le_abs_self y, abs_nonneg y]
    · simp only [u, hev, ↓reduceIte, zero_sub, abs_neg] at hm
      linarith [abs_pos.2 hy0]
  · rintro ⟨z, hz⟩; obtain ⟨K, hK⟩ := exists_nat_gt (|z| + 1)
    rcases Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 hz 1 one_pos) with ⟨N, hN⟩
    have hm := hN (2 * max K N) (by omega)
    have hev : Even (2 * max K N) := ⟨max K N, by ring⟩
    simp only [u, hev, ↓reduceIte, Real.dist_eq] at hm
    have hdiv : (2 * max K N) / 2 = max K N := by omega
    rw [hdiv] at hm
    have hzk : |z| + 1 < ((max K N : ℕ) : ℝ) := hK.trans_le (by exact_mod_cast le_max_left K N)
    linarith [(abs_lt.1 hm).2, le_abs_self z]

end ClusterLemma

/-! ### Internal Extrema and Monotone Cluster Helpers -/

section Helpers

variable {X : Type*} [Fintype X]

private noncomputable def maxDiff [Nonempty X] (f : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

private theorem le_maxDiff [Nonempty X] (f : X → ℝ) (x : X) : f x ≤ maxDiff f :=
  Finset.le_sup' f (Finset.mem_univ x)

private theorem exists_eq_maxDiff [Nonempty X] (f : X → ℝ) :
    ∃ x : X, f x = maxDiff f :=
  let ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f; ⟨x, hx.symm⟩

private theorem continuous_maxDiff [Nonempty X] : Continuous (maxDiff (X := X)) := by
  refine continuous_iff_continuousAt.2 fun f ↦ Metric.continuousAt_iff.2 fun ε hε ↦
    ⟨ε, hε, fun {g} hgf ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hn : ‖g - f‖ < ε := by simpa [dist_eq_norm] using hgf
  have h1 : maxDiff g ≤ maxDiff f + ‖g - f‖ := by
    rcases exists_eq_maxDiff g with ⟨x, hx⟩
    have hle : |g x - f x| ≤ ‖g - f‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (g - f) x
    linarith [le_abs_self (g x - f x), le_maxDiff f x]
  have h2 : maxDiff f ≤ maxDiff g + ‖g - f‖ := by
    rcases exists_eq_maxDiff f with ⟨x, hx⟩
    have hle : |g x - f x| ≤ ‖g - f‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (g - f) x
    linarith [neg_le_abs (g x - f x), le_maxDiff g x]
  exact ⟨by linarith, by linarith⟩

private noncomputable def minDiff [Nonempty X] (f : X → ℝ) : ℝ :=
  -maxDiff (fun x ↦ -f x)

private theorem minDiff_le [Nonempty X] (f : X → ℝ) (x : X) : minDiff f ≤ f x := by
  dsimp only [minDiff]; linarith [le_maxDiff (fun y ↦ -f y) x]

private theorem exists_eq_minDiff [Nonempty X] (f : X → ℝ) :
    ∃ x : X, f x = minDiff f :=
  let ⟨x, hx⟩ := exists_eq_maxDiff (fun y ↦ -f y); ⟨x, by dsimp only [minDiff]; linarith⟩

private theorem continuous_minDiff [Nonempty X] : Continuous (minDiff (X := X)) :=
  (continuous_maxDiff (X := X)).comp (continuous_pi fun x ↦ (continuous_apply x).neg) |>.neg

private theorem antitone_norm_sub_iterateOn {P : (X → ℝ) → (X → ℝ)}
    {Ω : Set (X → ℝ)} (hmaps : MapsTo P Ω Ω) (hnonexp : IsSupNonexpansiveOn P Ω)
    {f : X → ℝ} (hf : f ∈ Ω) :
    Antitone (fun n : ℕ ↦ ‖P (P^[n] f) - P^[n] f‖) :=
  antitone_nat_of_succ_le fun n ↦ by
    simpa only [Function.iterate_succ_apply'] using
      hnonexp (hmaps.iterate (n + 1) hf) (hmaps.iterate n hf)

private theorem antitone_maxDiff_sub_of_isConstAdditiveOn [Nonempty X]
    {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)} (hΩ : IsShiftInvariantSet Ω)
    (hmaps : MapsTo P Ω Ω) (hmono : MonotoneOn P Ω) (hadd : IsConstAdditiveOn P Ω)
    {f : X → ℝ} (hf : f ∈ Ω) :
    Antitone (fun n : ℕ ↦ maxDiff (fun x ↦ (P^[n + 1] f) x - (P^[n] f) x)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rcases exists_eq_maxDiff (fun x ↦ (P^[n + 2] f) x - (P^[n + 1] f) x) with ⟨x, hx⟩
    set lam := maxDiff (fun y ↦ (P^[n + 1] f) y - (P^[n] f) y)
    have hle : P^[n + 1] f ≤ fun y ↦ (P^[n] f) y + lam := fun y ↦ by
      linarith [le_maxDiff (fun z ↦ (P^[n + 1] f) z - (P^[n] f) z) y]
    have hP₁ : (P^[n + 2] f) x ≤ P (fun y ↦ (P^[n] f) y + lam) x := by
      rw [Function.iterate_succ_apply' P (n + 1) f]
      exact hmono (hmaps.iterate (n + 1) hf) (hΩ.add_const (hmaps.iterate n hf) lam) hle x
    have hP₂ := congr_fun (hadd (P^[n] f) (hmaps.iterate n hf) lam) x
    rw [← Function.iterate_succ_apply' P n f] at hP₂
    linarith

private theorem monotone_minDiff_sub_of_isConstAdditiveOn [Nonempty X]
    {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)} (hΩ : IsShiftInvariantSet Ω)
    (hmaps : MapsTo P Ω Ω) (hmono : MonotoneOn P Ω) (hadd : IsConstAdditiveOn P Ω)
    {f : X → ℝ} (hf : f ∈ Ω) :
    Monotone (fun n : ℕ ↦ minDiff (fun x ↦ (P^[n + 1] f) x - (P^[n] f) x)) :=
  monotone_nat_of_le_succ fun n ↦ by
    rcases exists_eq_minDiff (fun x ↦ (P^[n + 2] f) x - (P^[n + 1] f) x) with ⟨x, hx⟩
    set mu := minDiff (fun y ↦ (P^[n + 1] f) y - (P^[n] f) y)
    have hle : (fun y ↦ (P^[n] f) y + mu) ≤ P^[n + 1] f := fun y ↦ by
      linarith [minDiff_le (fun z ↦ (P^[n + 1] f) z - (P^[n] f) z) y]
    have hP₁ : P (fun y ↦ (P^[n] f) y + mu) x ≤ (P^[n + 2] f) x := by
      rw [Function.iterate_succ_apply' P (n + 1) f]
      exact hmono (hΩ.add_const (hmaps.iterate n hf) mu) (hmaps.iterate (n + 1) hf) hle x
    have hP₂ := congr_fun (hadd (P^[n] f) (hmaps.iterate n hf) mu) x
    rw [← Function.iterate_succ_apply' P n f] at hP₂
    linarith

private theorem mapClusterPt_comp_iterate {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hmaps : MapsTo P Ω Ω) (hnonexp : IsSupNonexpansiveOn P Ω)
    {u : ℕ → X → ℝ} (hu : ∀ n, u n ∈ Ω) {g : X → ℝ} (hg : g ∈ Ω)
    (hcluster : MapClusterPt g atTop u) (k : ℕ) :
    MapClusterPt (P^[k] g) atTop (fun n ↦ P^[k] (u n)) := by
  rw [mapClusterPt_iff_frequently] at hcluster ⊢; intro s hs
  rcases Metric.mem_nhds_iff.1 hs with ⟨ε, hε, hball⟩
  exact (hcluster (Metric.ball g ε) (Metric.ball_mem_nhds g hε)).mono fun n hn ↦
    hball (by rw [Metric.mem_ball, dist_eq_norm] at hn ⊢
              exact (hnonexp.iterate hmaps k (hu n) hg).trans_lt hn)

private theorem tendsto_antitone_of_mapClusterPt_on {Y : Type*} [Finite Y] {F : (Y → ℝ) → ℝ}
    {Ω : Set (Y → ℝ)} (hF : ContinuousOn F Ω) {u : ℕ → Y → ℝ} (hu : ∀ n, u n ∈ Ω)
    (hanti : Antitone (fun n ↦ F (u n))) {g : Y → ℝ} (hg : g ∈ Ω)
    (hcluster : MapClusterPt g atTop u) :
    Tendsto (fun n ↦ F (u n)) atTop (nhds (F g)) := by
  let _ := Fintype.ofFinite Y
  have hbdd : BddBelow (Set.range fun n ↦ F (u n)) := ⟨F g - 1, by
    rintro _ ⟨n, rfl⟩; by_contra hlt; push Not at hlt
    rcases Metric.continuousOn_iff.1 hF g hg 1 one_pos with ⟨δ, hδ, hFδ⟩
    rcases (Filter.frequently_atTop.1 ((mapClusterPt_iff_frequently.1 hcluster) _
      (Metric.ball_mem_nhds g hδ))) n with ⟨m, hm, hm_b⟩
    have hd := hFδ (u m) (hu m) (by simpa [Metric.mem_ball] using hm_b)
    rw [Real.dist_eq, abs_lt] at hd; linarith [hanti hm]⟩
  have hL := tendsto_atTop_ciInf hanti hbdd
  have hL_eq : (⨅ i, F (u i)) = F g := by
    by_contra hne
    have hpos : 0 < |F g - ⨅ i, F (u i)| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 (Ne.symm hne)))
    rcases Metric.continuousOn_iff.1 hF g hg _ hpos with ⟨δ, hδ, hFδ⟩
    rcases Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 hL _ hpos) with ⟨N, hN⟩
    rcases (Filter.frequently_atTop.1 ((mapClusterPt_iff_frequently.1 hcluster) _
      (Metric.ball_mem_nhds g hδ))) N with ⟨n, hn, hn_b⟩
    have h1 : |F (u n) - ⨅ i, F (u i)| < |F g - ⨅ i, F (u i)| / 2 := by
      simpa [Real.dist_eq] using hN n hn
    have h2 : |F (u n) - F g| < |F g - ⨅ i, F (u i)| / 2 := by
      simpa [Real.dist_eq] using hFδ (u n) (hu n) (by simpa [Metric.mem_ball] using hn_b)
    have htri := abs_sub_le (F g) (F (u n)) (⨅ i, F (u i))
    rw [abs_sub_comm (F g) (F (u n))] at htri; linarith
  rwa [← hL_eq]

private theorem tendsto_monotone_of_mapClusterPt_on {Y : Type*} [Finite Y] {F : (Y → ℝ) → ℝ}
    {Ω : Set (Y → ℝ)} (hF : ContinuousOn F Ω) {u : ℕ → Y → ℝ} (hu : ∀ n, u n ∈ Ω)
    (hmono : Monotone (fun n ↦ F (u n))) {g : Y → ℝ} (hg : g ∈ Ω)
    (hcluster : MapClusterPt g atTop u) :
    Tendsto (fun n ↦ F (u n)) atTop (nhds (F g)) := by
  simpa using (tendsto_antitone_of_mapClusterPt_on hF.neg hu
    (fun _ _ hmn ↦ neg_le_neg (hmono hmn)) hg hcluster).neg

private theorem exists_frequently_norm_lt {u : ℕ → X → ℝ} {g : X → ℝ}
    (hcluster : MapClusterPt g atTop u) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, ‖u n - g‖ < ε := by
  rcases (Filter.frequently_atTop.1 ((mapClusterPt_iff_frequently.1 hcluster) _
    (Metric.ball_mem_nhds g hε))) N with ⟨n, hn, hm⟩
  exact ⟨n, hn, by simpa [Metric.mem_ball, dist_eq_norm] using hm⟩

end Helpers

/-! ### Finite Accumulation Point Convergence -/

section FiniteClusterConvergence

variable {X : Type*} [Fintype X] [Nonempty X]

private theorem exists_coord_eq_add_or_sub_mul {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hΩ : IsShiftInvariantSet Ω) (hmaps : MapsTo P Ω Ω)
    (hstrict : IsCoordStrictMonoOn P Ω) (hnonexp : IsSupNonexpansiveOn P Ω)
    {g : X → ℝ} (hg : g ∈ Ω) (hlam : ∀ k : ℕ, ‖P^[k + 1] g - P^[k] g‖ = ‖P g - g‖) (k : ℕ) :
    ∃ x : X, |(P^[k] g) x - g x| = k * ‖P g - g‖ := by
  set L : ℝ := ‖P g - g‖
  have hL_nn : 0 ≤ L := norm_nonneg _
  have hex : ∃ x : X, |(P^[k + 1] g) x - (P^[k] g) x| = L := by
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := X))
      (fun x : X ↦ ‖(P^[k + 1] g - P^[k] g) x‖)
    refine ⟨x, le_antisymm ?_ ?_⟩
    · simpa [Real.norm_eq_abs] using (norm_le_pi_norm (P^[k + 1] g - P^[k] g) x).trans_eq (hlam k)
    · rw [← hlam k, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro y
      have hy := (Finset.le_sup' (fun z : X ↦ ‖(P^[k + 1] g - P^[k] g) z‖)
        (Finset.mem_univ y)).trans_eq hx
      simpa [Real.norm_eq_abs] using hy
  rcases hex with ⟨x, hx⟩
  have hback : ∀ (s : ℝ), ((P^[k + 1] g) x - (P^[k] g) x = s * L) → (s = 1 ∨ s = -1) →
      ∀ l ≤ k, (P^[l + 1] g) x - (P^[l] g) x = s * L := fun s hxk hs l hlk ↦ by
    have hdesc : ∀ m : ℕ, (P^[m + 2] g) x - (P^[m + 1] g) x = s * L →
        (P^[m + 1] g) x - (P^[m] g) x = s * L := fun m hm ↦ by
      rcases hs with rfl | rfl
      · have hle_m : P^[m + 1] g ≤ fun y ↦ (P^[m] g) y + L := fun y ↦ by
          have hy := (norm_le_pi_norm (P^[m + 1] g - P^[m] g) y).trans_eq (hlam m)
          rw [Pi.sub_apply, Real.norm_eq_abs] at hy; linarith [(le_abs_self _).trans hy]
        by_contra hne
        have hP₁ : (P^[m + 2] g) x < P (fun y ↦ (P^[m] g) y + L) x := by
          rw [Function.iterate_succ_apply' P (m + 1) g]
          exact hstrict (hΩ.add_const (hmaps.iterate m hg) L) (hmaps.iterate (m + 1) hg)
            hle_m x (lt_of_le_of_ne (hle_m x) fun heq ↦ hne (by linarith))
        have hP₂ := hnonexp.add_const_le hΩ (hmaps.iterate m hg) hL_nn x
        rw [← Function.iterate_succ_apply' P m g] at hP₂; linarith
      · have hle_m : (fun y ↦ (P^[m] g) y - L) ≤ P^[m + 1] g := fun y ↦ by
          have hy := (norm_le_pi_norm (P^[m + 1] g - P^[m] g) y).trans_eq (hlam m)
          rw [Pi.sub_apply, Real.norm_eq_abs] at hy
          linarith [neg_le_abs ((P^[m + 1] g) y - (P^[m] g) y)]
        by_contra hne
        have hP₁ : P (fun y ↦ (P^[m] g) y - L) x < (P^[m + 2] g) x := by
          rw [Function.iterate_succ_apply' P (m + 1) g]
          exact hstrict (hmaps.iterate (m + 1) hg) (hΩ.sub_const (hmaps.iterate m hg) L)
            hle_m x (lt_of_le_of_ne (hle_m x) fun heq ↦ hne (by linarith))
        have hP₂ := hnonexp.sub_const_ge hΩ (hmaps.iterate m hg) hL_nn x
        rw [← Function.iterate_succ_apply' P m g] at hP₂; linarith
    have hind : ∀ d l, l + d = k → (P^[l + 1] g) x - (P^[l] g) x = s * L := fun d ↦ by
      induction d with
      | zero => intro l hl; rw [show l = k by omega]; exact hxk
      | succ d ih => intro l hl; exact hdesc l (ih (l + 1) (by omega))
    exact hind (k - l) l (Nat.add_sub_of_le hlk)
  have hsum : ∀ (s : ℝ) (m : ℕ), (∀ l < m, (P^[l + 1] g) x - (P^[l] g) x = s * L) →
      (P^[m] g) x - g x = m * (s * L) := fun s m hs ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
        have h1 := ih (fun l hl ↦ hs l (Nat.lt_succ_of_lt hl))
        have h2 := hs m (Nat.lt_succ_self m)
        push_cast; linarith
  rcases abs_eq hL_nn |>.1 hx with hxpos | hxneg
  · exact ⟨x, by
      rw [hsum 1 k (fun l hl ↦ hback 1 (by linarith) (Or.inl rfl) l (le_of_lt hl)), one_mul,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hL_nn)]⟩
  · exact ⟨x, by
      rw [hsum (-1) k (fun l hl ↦ hback (-1) (by linarith) (Or.inr rfl) l (le_of_lt hl)),
        show (k : ℝ) * (-1 * L) = -((k : ℝ) * L) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hL_nn)]⟩

/-- For an $\ell^\infty$-non-expansive coordinatewise strictly monotone operator `P` on an
admissible domain `Ω`, every finite accumulation point `g` of an orbit `P^[n] f` (`f ∈ Ω`) is a
fixed point of `P`. -/
theorem isFixedPt_of_mapClusterPt_iterateOn {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hΩ : IsNLMCDomain Ω) (hmaps : MapsTo P Ω Ω)
    (hstrict : IsCoordStrictMonoOn P Ω) (hnonexp : IsSupNonexpansiveOn P Ω)
    {f g : X → ℝ} (hf : f ∈ Ω) (hcluster : MapClusterPt g atTop (fun n ↦ P^[n] f)) :
    P g = g := by
  have hg : g ∈ Ω := mapClusterPt_iterate_mem hΩ hmaps hf hcluster
  have hanti := antitone_norm_sub_iterateOn hmaps hnonexp hf
  have hnorm_eq : ∀ k : ℕ, ‖P^[k + 1] g - P^[k] g‖ = ‖P g - g‖ := fun k ↦ by
    have hclk : MapClusterPt (P^[k] g) atTop (fun n ↦ P^[n + k] f) := by
      have heq : (fun n ↦ P^[n + k] f) = fun n ↦ P^[k] (P^[n] f) := by
        ext n x; simp [Function.iterate_add_apply, add_comm]
      rw [heq]
      exact mapClusterPt_comp_iterate hmaps hnonexp (fun n ↦ hmaps.iterate n hf) hg hcluster k
    have hlim0 := tendsto_antitone_of_mapClusterPt_on
      (hnonexp.continuousOn.sub continuousOn_id).norm (fun n ↦ hmaps.iterate n hf) hanti hg hcluster
    have hlimk := tendsto_antitone_of_mapClusterPt_on
      (hnonexp.continuousOn.sub continuousOn_id).norm (fun n ↦ hmaps.iterate (n + k) hf)
      (fun _ _ hmn ↦ hanti (Nat.add_le_add_right hmn k)) (hmaps.iterate k hg) hclk
    have huniq := tendsto_nhds_unique hlimk (hlim0.comp (tendsto_add_atTop_nat k))
    change ‖P (P^[k] g) - P^[k] g‖ = ‖P g - g‖ at huniq
    rwa [← Function.iterate_succ_apply' P k g] at huniq
  by_contra hne
  have hL_pos : 0 < ‖P g - g‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ‖P g - g‖)
  have hK' : 2 < (K : ℝ) * ‖P g - g‖ := by rwa [div_lt_iff₀ hL_pos] at hK
  rcases exists_frequently_norm_lt hcluster 1 one_pos 0 with ⟨n₁, _, hn₁⟩
  rcases exists_frequently_norm_lt hcluster 1 one_pos (n₁ + K) with ⟨n₂, hn₂_ge, hn₂⟩
  rcases exists_coord_eq_add_or_sub_mul hΩ.isShiftInvariantSet hmaps hstrict hnonexp hg
    hnorm_eq (n₂ - n₁) with ⟨x, hxk⟩
  have hnonexp_k : ‖P^[n₂] f - P^[n₂ - n₁] g‖ ≤ ‖P^[n₁] f - g‖ := by
    have := hnonexp.iterate hmaps (n₂ - n₁) (hmaps.iterate n₁ hf) hg
    rwa [← Function.iterate_add_apply, show (n₂ - n₁) + n₁ = n₂ by omega] at this
  have hx1 : |(P^[n₂] f) x - (P^[n₂ - n₁] g) x| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ x).trans (hnonexp_k.trans (le_of_lt hn₁))
  have hx2 : |(P^[n₂] f) x - g x| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (P^[n₂] f - g) x).trans (le_of_lt hn₂)
  have htri := abs_sub_le ((P^[n₂ - n₁] g) x) ((P^[n₂] f) x) (g x)
  rw [abs_sub_comm ((P^[n₂ - n₁] g) x) ((P^[n₂] f) x)] at htri
  have hkx : (K : ℝ) * ‖P g - g‖ ≤ ((n₂ - n₁ : ℕ) : ℝ) * ‖P g - g‖ := by
    gcongr; exact_mod_cast (by omega : K ≤ n₂ - n₁)
  linarith

/-- For an $\ell^\infty$-non-expansive coordinatewise strictly monotone operator `P` on an
admissible domain `Ω`, if `P^[n] f` (`f ∈ Ω`) has a finite accumulation point `g`, then `P g = g`
and `P^[n] f → g`. -/
theorem tendsto_iterate_of_mapClusterPtOn {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hΩ : IsNLMCDomain Ω) (hmaps : MapsTo P Ω Ω)
    (hstrict : IsCoordStrictMonoOn P Ω) (hnonexp : IsSupNonexpansiveOn P Ω)
    {f g : X → ℝ} (hf : f ∈ Ω) (hcluster : MapClusterPt g atTop (fun n ↦ P^[n] f)) :
    P g = g ∧ Tendsto (fun n ↦ P^[n] f) atTop (nhds g) := by
  have hg := mapClusterPt_iterate_mem hΩ hmaps hf hcluster
  have hfix := isFixedPt_of_mapClusterPt_iterateOn hΩ hmaps hstrict hnonexp hf hcluster
  refine ⟨hfix, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have hanti : Antitone (fun n : ℕ ↦ ‖P^[n] f - g‖) := antitone_nat_of_succ_le fun n ↦ by
    have := hnonexp (hmaps.iterate n hf) hg
    rwa [← Function.iterate_succ_apply' P n f, hfix] at this
  simpa [sub_self, norm_zero] using
    tendsto_antitone_of_mapClusterPt_on (continuous_id.sub continuous_const).norm.continuousOn
      (fun n ↦ hmaps.iterate n hf) hanti hg hcluster

/-- For a global $\ell^\infty$-non-expansive coordinatewise strictly monotone operator `P` on
`X → ℝ`, if `P^[n] f` has a finite accumulation point `g`, then `P g = g` and `P^[n] f → g`. -/
theorem tendsto_iterate_of_mapClusterPt {P : (X → ℝ) → (X → ℝ)}
    (hstrict : IsCoordStrictMono P) (hnonexp : IsSupNonexpansive P)
    {f g : X → ℝ} (hcluster : MapClusterPt g atTop (fun n ↦ P^[n] f)) :
    P g = g ∧ Tendsto (fun n ↦ P^[n] f) atTop (nhds g) :=
  tendsto_iterate_of_mapClusterPtOn isNLMCDomain_univ (mapsTo_univ P Set.univ)
    ((isCoordStrictMono_iff_on_univ P).1 hstrict) ((isSupNonexpansive_iff_on_univ P).1 hnonexp)
    trivial hcluster

end FiniteClusterConvergence

/-! ### Constant-Additive Centered Convergence and Uniqueness -/

section ConstAdditiveConvergence

variable {X : Type*}

private theorem iterate_const_shift_add {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hmaps : MapsTo P Ω Ω) (hadd : IsConstAdditiveOn P Ω) {g : X → ℝ} (hg : g ∈ Ω) {c : ℝ}
    (hPg : P g = fun x ↦ g x + c) : ∀ k : ℕ, P^[k] g = fun x ↦ g x + k * c
  | 0 => by ext x; simp
  | k + 1 => by
      ext x
      rw [Function.iterate_succ_apply', iterate_const_shift_add hmaps hadd hg hPg k,
        congr_fun (hadd g hg (k * c)) x, congr_fun hPg x]
      push_cast; ring

/-- Uniqueness of the additive eigenvalue: if `P` is $\ell^\infty$-non-expansive and constant
additive on `Ω`, and `P g₁ = g₁ + c₁ · 1`, `P g₂ = g₂ + c₂ · 1` for `g₁, g₂ ∈ Ω`, then
`c₁ = c₂`. -/
theorem add_const_eq_of_isSupNonexpansiveOn [Fintype X] [Nonempty X] {P : (X → ℝ) → (X → ℝ)}
    {Ω : Set (X → ℝ)} (hmaps : MapsTo P Ω Ω) (hnonexp : IsSupNonexpansiveOn P Ω)
    (hadd : IsConstAdditiveOn P Ω) {g₁ g₂ : X → ℝ} (hg₁ : g₁ ∈ Ω) (hg₂ : g₂ ∈ Ω) {c₁ c₂ : ℝ}
    (h₁ : P g₁ = fun x ↦ g₁ x + c₁) (h₂ : P g₂ = fun x ↦ g₂ x + c₂) : c₁ = c₂ := by
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖g₁ - g₂‖ / |c₁ - c₂|)
  have hn' : 2 * ‖g₁ - g₂‖ < (n : ℝ) * |c₁ - c₂| := by
    rwa [div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 hne))] at hn
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1 := (norm_le_pi_norm (P^[n] g₁ - P^[n] g₂) x₀).trans (hnonexp.iterate hmaps n hg₁ hg₂)
  have h2 : |g₁ x₀ - g₂ x₀| ≤ ‖g₁ - g₂‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (g₁ - g₂) x₀
  rw [Pi.sub_apply, iterate_const_shift_add hmaps hadd hg₁ h₁ n,
    iterate_const_shift_add hmaps hadd hg₂ h₂ n, Real.norm_eq_abs] at h1
  have htri : (n : ℝ) * |c₁ - c₂| ≤ |g₁ x₀ + n * c₁ - (g₂ x₀ + n * c₂)| + |g₁ x₀ - g₂ x₀| := by
    have hmul : |(g₁ x₀ + n * c₁ - (g₂ x₀ + n * c₂)) - (g₁ x₀ - g₂ x₀)| =
        (n : ℝ) * |c₁ - c₂| := by
      rw [show (g₁ x₀ + n * c₁ - (g₂ x₀ + n * c₂)) - (g₁ x₀ - g₂ x₀) = (n : ℝ) * (c₁ - c₂) by ring,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [← hmul]; exact abs_sub _ _
  linarith

private theorem exists_const_shift_of_mapClusterPt_centered [Finite X] [Nonempty X]
    {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)} (hΩ : IsNLMCDomain Ω) (hmaps : MapsTo P Ω Ω)
    (hmono : MonotoneOn P Ω) (hstrict : IsCoordStrictMonoOn P Ω) (hadd : IsConstAdditiveOn P Ω)
    {f g : X → ℝ} (hf : f ∈ Ω) {x₀ : X}
    (hcluster : MapClusterPt g atTop (nlmcCenteredOrbit P f x₀)) :
    g ∈ Ω ∧ g x₀ = 0 ∧ ∃ c : ℝ, P g = fun x ↦ g x + c := by
  let _ := Fintype.ofFinite X
  have hnonexp :=
    isSupNonexpansiveOn_of_monotoneOn_isConstAdditiveOn hΩ.isShiftInvariantSet hmono hadd
  have hg := mapClusterPt_nlmcCenteredOrbit_mem hΩ hmaps hf hcluster
  have hg0 := mapClusterPt_nlmcCenteredOrbit_self hcluster
  have hu_mem := nlmcCenteredOrbit_mem hΩ.isShiftInvariantSet hmaps hf x₀
  have hdiff_c : ∀ n k : ℕ, P^[k] (nlmcCenteredOrbit P f x₀ n) =
      fun x ↦ (P^[n + k] f) x - (P^[n] f) x₀ := fun n k ↦ by
    ext x
    have hx := congr_fun (hadd.iterate hmaps k (P^[n] f) (hmaps.iterate n hf) (-(P^[n] f) x₀)) x
    rwa [← Function.iterate_add_apply, add_comm k n] at hx
  have hsub_c : ∀ n k : ℕ,
      (fun x ↦ P (P^[k] (nlmcCenteredOrbit P f x₀ n)) x -
        (P^[k] (nlmcCenteredOrbit P f x₀ n)) x) =
        fun x ↦ (P^[n + k + 1] f) x - (P^[n + k] f) x := fun n k ↦ by
    ext x
    have h1 := congr_fun (hdiff_c n (k + 1)) x
    have h2 := congr_fun (hdiff_c n k) x
    rw [Function.iterate_succ_apply', show n + (k + 1) = n + k + 1 by omega] at h1
    linarith
  have hconst_ext : ∀ (F : (X → ℝ) → ℝ), ContinuousOn (fun u ↦ F (fun x ↦ P u x - u x)) Ω →
      (∀ u₁ u₂, (∀ x, u₁ x = u₂ x) → F u₁ = F u₂) →
      (Antitone (fun n ↦ F (fun x ↦ (P^[n + 1] f) x - (P^[n] f) x)) ∨
        Monotone (fun n ↦ F (fun x ↦ (P^[n + 1] f) x - (P^[n] f) x))) →
      ∀ k : ℕ, F (fun x ↦ P (P^[k] g) x - (P^[k] g) x) = F (fun x ↦ P g x - g x) :=
      fun F hF hFe hmon k ↦ by
    have hclk := mapClusterPt_comp_iterate hmaps hnonexp hu_mem hg hcluster k
    have heq0 : (fun n ↦ F (fun x ↦ P (nlmcCenteredOrbit P f x₀ n) x -
        nlmcCenteredOrbit P f x₀ n x)) =
        fun n ↦ F (fun x ↦ (P^[n + 1] f) x - (P^[n] f) x) := by
      ext n; exact hFe _ _ fun x ↦ congr_fun (hsub_c n 0) x
    have heqk : (fun n ↦ F (fun x ↦ P (P^[k] (nlmcCenteredOrbit P f x₀ n)) x -
        (P^[k] (nlmcCenteredOrbit P f x₀ n)) x)) =
        fun n ↦ F (fun x ↦ (P^[n + k + 1] f) x - (P^[n + k] f) x) := by
      ext n; exact hFe _ _ fun x ↦ congr_fun (hsub_c n k) x
    rcases hmon with ha | hm
    · have h0 := tendsto_antitone_of_mapClusterPt_on hF hu_mem (by rw [heq0]; exact ha) hg hcluster
      have hk := tendsto_antitone_of_mapClusterPt_on hF (fun n ↦ hmaps.iterate k (hu_mem n))
        (by rw [heqk]; exact fun _ _ hmn ↦ ha (Nat.add_le_add_right hmn k))
        (hmaps.iterate k hg) hclk
      rw [heq0] at h0; rw [heqk] at hk
      exact tendsto_nhds_unique hk (h0.comp (tendsto_add_atTop_nat k))
    · have h0 := tendsto_monotone_of_mapClusterPt_on hF hu_mem (by rw [heq0]; exact hm) hg hcluster
      have hk := tendsto_monotone_of_mapClusterPt_on hF (fun n ↦ hmaps.iterate k (hu_mem n))
        (by rw [heqk]; exact fun _ _ hmn ↦ hm (Nat.add_le_add_right hmn k))
        (hmaps.iterate k hg) hclk
      rw [heq0] at h0; rw [heqk] at hk
      exact tendsto_nhds_unique hk (h0.comp (tendsto_add_atTop_nat k))
  have hmax_eq := hconst_ext maxDiff (continuous_maxDiff.comp_continuousOn
    (hnonexp.continuousOn.sub continuousOn_id)) (fun _ _ h ↦ by congr 1; exact funext h)
    (Or.inl (antitone_maxDiff_sub_of_isConstAdditiveOn hΩ.isShiftInvariantSet hmaps hmono hadd hf))
  have hmin_eq := hconst_ext minDiff (continuous_minDiff.comp_continuousOn
    (hnonexp.continuousOn.sub continuousOn_id)) (fun _ _ h ↦ by congr 1; exact funext h)
    (Or.inr (monotone_minDiff_sub_of_isConstAdditiveOn hΩ.isShiftInvariantSet hmaps hmono hadd hf))
  set cmax := maxDiff (fun x ↦ P g x - g x)
  set cmin := minDiff (fun x ↦ P g x - g x)
  have hex_step : ∀ (c : ℝ),
      (∀ m, (∀ y, (P^[m + 1] g) y ≤ (P^[m] g) y + c) ∨
        (∀ y, (P^[m] g) y + c ≤ (P^[m + 1] g) y)) →
      ∀ k : ℕ, (∃ x : X, P (P^[k] g) x - (P^[k] g) x = c) →
      ∃ x : X, (P^[k] g) x = g x + k * c := by
    intro c hside k ⟨x, hx⟩
    have hback : ∀ l ≤ k, (P^[l + 1] g) x - (P^[l] g) x = c := fun l hlk ↦ by
      have hdesc : ∀ m : ℕ, (P^[m + 2] g) x - (P^[m + 1] g) x = c →
          (P^[m + 1] g) x - (P^[m] g) x = c := fun m hm ↦ by
        rcases hside m with hle_m | hle_m
        · by_contra hne
          have hP₁ : (P^[m + 2] g) x < P (fun y ↦ (P^[m] g) y + c) x := by
            rw [Function.iterate_succ_apply' P (m + 1) g]
            exact hstrict (hΩ.isShiftInvariantSet.add_const (hmaps.iterate m hg) c)
              (hmaps.iterate (m + 1) hg) hle_m x
              (lt_of_le_of_ne (hle_m x) fun heq ↦ hne (by linarith))
          have hP₂ := congr_fun (hadd (P^[m] g) (hmaps.iterate m hg) c) x
          rw [← Function.iterate_succ_apply' P m g] at hP₂; linarith
        · by_contra hne
          have hP₁ : P (fun y ↦ (P^[m] g) y + c) x < (P^[m + 2] g) x := by
            rw [Function.iterate_succ_apply' P (m + 1) g]
            exact hstrict (hmaps.iterate (m + 1) hg)
              (hΩ.isShiftInvariantSet.add_const (hmaps.iterate m hg) c) hle_m x
              (lt_of_le_of_ne (hle_m x) fun heq ↦ hne (by linarith))
          have hP₂ := congr_fun (hadd (P^[m] g) (hmaps.iterate m hg) c) x
          rw [← Function.iterate_succ_apply' P m g] at hP₂; linarith
      have hind : ∀ d l : ℕ, l + d = k → (P^[l + 1] g) x - (P^[l] g) x = c := fun d ↦ by
        induction d with
        | zero => intro l hl; rw [show l = k by omega, Function.iterate_succ_apply']; exact hx
        | succ d ih => intro l hl; exact hdesc l (ih (l + 1) (by omega))
      exact hind (k - l) l (Nat.add_sub_of_le hlk)
    have hsum : ∀ m ≤ k, (P^[m] g) x = g x + m * c := fun m hm ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
          have h1 := ih (Nat.le_of_succ_le hm)
          have h2 := hback m (Nat.le_of_succ_le hm)
          push_cast; linarith
    exact ⟨x, hsum k le_rfl⟩
  have hc_eq : cmax = cmin := by
    by_contra hne
    have hcm : cmin < cmax := lt_of_le_of_ne (by
      obtain ⟨x'⟩ := ‹Nonempty X›
      exact (minDiff_le (fun x ↦ P g x - g x) x').trans (le_maxDiff (fun x ↦ P g x - g x) x'))
      (Ne.symm hne)
    obtain ⟨K, hK⟩ := exists_nat_gt (4 / (cmax - cmin))
    have hK' : 4 < (K : ℝ) * (cmax - cmin) := by rwa [div_lt_iff₀ (sub_pos.2 hcm)] at hK
    rcases exists_frequently_norm_lt hcluster 1 one_pos 0 with ⟨n₁, _, hn₁⟩
    rcases exists_frequently_norm_lt hcluster 1 one_pos (n₁ + K) with ⟨n₂, hn₂_ge, hn₂⟩
    let k := n₂ - n₁
    rcases exists_eq_maxDiff (fun x ↦ P (P^[k] g) x - (P^[k] g) x) with ⟨x₀', hx₀'⟩
    rcases hex_step cmax (fun m ↦ Or.inl fun y ↦ by
      have := (le_maxDiff (fun z ↦ P (P^[m] g) z - (P^[m] g) z) y).trans_eq (hmax_eq m)
      rw [Function.iterate_succ_apply']; linarith) k ⟨x₀', hx₀'.trans (hmax_eq k)⟩ with ⟨x, hxk⟩
    rcases exists_eq_minDiff (fun y ↦ P (P^[k] g) y - (P^[k] g) y) with ⟨y₀', hy₀'⟩
    rcases hex_step cmin (fun m ↦ Or.inr fun z ↦ by
      have := (hmin_eq m).symm.le.trans (minDiff_le (fun w ↦ P (P^[m] g) w - (P^[m] g) w) z)
      rw [Function.iterate_succ_apply']; linarith) k ⟨y₀', hy₀'.trans (hmin_eq k)⟩ with ⟨y, hyk⟩
    have hne_k := (hnonexp.iterate hmaps k (hu_mem n₁) hg).trans (le_of_lt hn₁)
    have hxb := (norm_le_pi_norm (P^[k] (nlmcCenteredOrbit P f x₀ n₁) - P^[k] g) x).trans hne_k
    have hyb := (norm_le_pi_norm (P^[k] (nlmcCenteredOrbit P f x₀ n₁) - P^[k] g) y).trans hne_k
    have hdx := congr_fun (hdiff_c n₁ k) x; have hdy := congr_fun (hdiff_c n₁ k) y
    rw [show n₁ + k = n₂ by omega] at hdx hdy
    rw [Pi.sub_apply, Real.norm_eq_abs, hdx] at hxb
    rw [Pi.sub_apply, Real.norm_eq_abs, hdy] at hyb
    have hxd := (norm_le_pi_norm (nlmcCenteredOrbit P f x₀ n₂ - g) x).trans (le_of_lt hn₂)
    have hyd := (norm_le_pi_norm (nlmcCenteredOrbit P f x₀ n₂ - g) y).trans (le_of_lt hn₂)
    rw [Pi.sub_apply, nlmcCenteredOrbit_apply, Real.norm_eq_abs] at hxd hyd
    have hKm : (K : ℝ) * (cmax - cmin) ≤ (k : ℝ) * (cmax - cmin) := by
      gcongr; exact_mod_cast (by omega : K ≤ k)
    linarith [(abs_le.1 hxb).1, (abs_le.1 hxd).2, (abs_le.1 hyb).2, (abs_le.1 hyd).1]
  exact ⟨hg, hg0, cmax, funext fun x ↦ by
    linarith [minDiff_le (fun y ↦ P g y - g y) x, le_maxDiff (fun y ↦ P g y - g y) x]⟩

/-- Under monotonicity, coordinatewise strict monotonicity, and constant additivity on an
admissible domain `Ω` over a finite nonempty state space `X`, any finite accumulation point `g` of
`nlmcCenteredOrbit P f x₀` (`f ∈ Ω`) is the limit of the centered orbit and satisfies
`g x₀ = 0` and `P g = g + c · 1` for some `c : ℝ`. -/
theorem tendsto_nlmcCenteredOrbit_of_isConstAdditiveOn [Finite X] [Nonempty X]
    {P : (X → ℝ) → (X → ℝ)}
    {Ω : Set (X → ℝ)} (hΩ : IsNLMCDomain Ω) (hmaps : MapsTo P Ω Ω) (hmono : MonotoneOn P Ω)
    (hstrict : IsCoordStrictMonoOn P Ω) (hadd : IsConstAdditiveOn P Ω)
    {f g : X → ℝ} (hf : f ∈ Ω) {x₀ : X}
    (hcluster : MapClusterPt g atTop (nlmcCenteredOrbit P f x₀)) :
    Tendsto (nlmcCenteredOrbit P f x₀) atTop (nhds g) ∧
      g x₀ = 0 ∧ ∃ c : ℝ, P g = fun x ↦ g x + c := by
  let _ := Fintype.ofFinite X
  have hnonexp :=
    isSupNonexpansiveOn_of_monotoneOn_isConstAdditiveOn hΩ.isShiftInvariantSet hmono hadd
  rcases exists_const_shift_of_mapClusterPt_centered hΩ hmaps hmono hstrict hadd hf hcluster with
    ⟨hg, hg0, c, hPg⟩
  refine ⟨?_, hg0, c, hPg⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases exists_frequently_norm_lt hcluster (ε / 2) (half_pos hε) 0 with ⟨n₀, _, hn₀⟩
  refine ⟨n₀, fun n hn ↦ ?_⟩
  let k := n - n₀
  have hne_k := (hnonexp.iterate hmaps k
    (nlmcCenteredOrbit_mem hΩ.isShiftInvariantSet hmaps hf x₀ n₀) hg).trans_lt hn₀
  have hdiff_k : P^[k] (nlmcCenteredOrbit P f x₀ n₀) = fun x ↦ (P^[n] f) x - (P^[n₀] f) x₀ := by
    ext x
    have hx := congr_fun
      (hadd.iterate hmaps k (P^[n₀] f) (hmaps.iterate n₀ hf) (-(P^[n₀] f) x₀)) x
    rwa [← Function.iterate_add_apply, add_comm k n₀, Nat.add_sub_of_le hn] at hx
  rw [hdiff_k, iterate_const_shift_add hmaps hadd hg hPg k] at hne_k
  have hx₀_b : |(P^[n] f) x₀ - (P^[n₀] f) x₀ - k * c| < ε / 2 := by
    have hle := norm_le_pi_norm (fun x ↦ (P^[n] f) x - (P^[n₀] f) x₀ - (g x + k * c)) x₀
    change |(P^[n] f) x₀ - (P^[n₀] f) x₀ - (g x₀ + k * c)| ≤ _ at hle
    rw [hg0, zero_add] at hle; exact hle.trans_lt hne_k
  rw [dist_eq_norm, pi_norm_lt_iff hε]; intro x
  have hx_b : |(P^[n] f) x - (P^[n₀] f) x₀ - (g x + k * c)| < ε / 2 := by
    simpa [Real.norm_eq_abs] using
      (norm_le_pi_norm (fun y ↦ (P^[n] f) y - (P^[n₀] f) x₀ - (g y + k * c)) x).trans_lt hne_k
  rw [Pi.sub_apply, nlmcCenteredOrbit_apply, Real.norm_eq_abs,
    show (P^[n] f) x - (P^[n] f) x₀ - g x = ((P^[n] f) x - (P^[n₀] f) x₀ - (g x + k * c)) -
      ((P^[n] f) x₀ - (P^[n₀] f) x₀ - k * c) by ring]
  exact (abs_sub _ _).trans_lt (by linarith)

/-- Under monotonicity, coordinatewise strict monotonicity, constant additivity, and nonlinear
connectedness on an admissible domain `Ω`, any two centered accumulation points `g₁` (at `x₁`) and
`g₂` (at `x₂`) are limits of their centered orbits and satisfy `g₂ y = g₁ y - g₁ x₂`. -/
theorem tendsto_nlmcCenteredOrbit_unique_of_isNLMCConnectedOn [Finite X] [Nonempty X]
    {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)} (hΩ : IsNLMCDomain Ω) (hmaps : MapsTo P Ω Ω)
    (hmono : MonotoneOn P Ω) (hstrict : IsCoordStrictMonoOn P Ω) (hadd : IsConstAdditiveOn P Ω)
    (hconn : IsNLMCConnectedOn P Ω) {f₁ f₂ g₁ g₂ : X → ℝ} (hf₁ : f₁ ∈ Ω) (hf₂ : f₂ ∈ Ω)
    {x₁ x₂ : X} (hcluster₁ : MapClusterPt g₁ atTop (nlmcCenteredOrbit P f₁ x₁))
    (hcluster₂ : MapClusterPt g₂ atTop (nlmcCenteredOrbit P f₂ x₂)) :
    Tendsto (nlmcCenteredOrbit P f₁ x₁) atTop (nhds g₁) ∧
      Tendsto (nlmcCenteredOrbit P f₂ x₂) atTop (nhds g₂) ∧
      g₂ = fun y ↦ g₁ y - g₁ x₂ := by
  let _ := Fintype.ofFinite X
  have hnonexp :=
    isSupNonexpansiveOn_of_monotoneOn_isConstAdditiveOn hΩ.isShiftInvariantSet hmono hadd
  rcases tendsto_nlmcCenteredOrbit_of_isConstAdditiveOn hΩ hmaps hmono hstrict hadd hf₁
    hcluster₁ with ⟨ht₁, _, c₁, hPg₁⟩
  rcases tendsto_nlmcCenteredOrbit_of_isConstAdditiveOn hΩ hmaps hmono hstrict hadd hf₂
    hcluster₂ with ⟨ht₂, hx₂, c₂, hPg₂⟩
  have hg₁ := mapClusterPt_nlmcCenteredOrbit_mem hΩ hmaps hf₁ hcluster₁
  have hg₂ := mapClusterPt_nlmcCenteredOrbit_mem hΩ hmaps hf₂ hcluster₂
  have hc_eq := add_const_eq_of_isSupNonexpansiveOn hmaps hnonexp hadd hg₁ hg₂ hPg₁ hPg₂
  subst hc_eq
  rcases hconn with ⟨n₀, _, hconn⟩
  have hshift : ∃ a : ℝ, g₁ = fun y ↦ g₂ y + a := by
    let a := maxDiff (fun y ↦ g₁ y - g₂ y); refine ⟨a, ?_⟩
    have hle : g₁ ≤ fun y ↦ g₂ y + a := fun y ↦ by linarith [le_maxDiff (fun z ↦ g₁ z - g₂ z) y]
    rcases exists_eq_maxDiff (fun y ↦ g₁ y - g₂ y) with ⟨y₀, hy₀⟩
    ext x; by_contra hne
    have hP_lt := hconn (hΩ.isShiftInvariantSet.add_const hg₂ a) hg₁ hle x
      (lt_of_le_of_ne (hle x) hne) y₀
    have hL := congr_fun (iterate_const_shift_add hmaps hadd hg₁ hPg₁ n₀) y₀
    have hR := congr_fun (hadd.iterate hmaps n₀ g₂ hg₂ a) y₀
    rw [congr_fun (iterate_const_shift_add hmaps hadd hg₂ hPg₂ n₀) y₀] at hR; linarith
  rcases hshift with ⟨a, rfl⟩
  exact ⟨ht₁, ht₂, by ext y; linarith [hx₂]⟩

/-- Global form on `X → ℝ`: under monotonicity, coordinatewise strict monotonicity, and constant
additivity, any finite accumulation point `g` of `nlmcCenteredOrbit P f x₀` is the limit of the
centered orbit and satisfies `g x₀ = 0` and `P g = g + c · 1`. -/
theorem tendsto_nlmcCenteredOrbit_of_isConstAdditive [Finite X] [Nonempty X]
    {P : (X → ℝ) → (X → ℝ)} (hmono : Monotone P) (hstrict : IsCoordStrictMono P)
    (hadd : IsConstAdditive P) {f g : X → ℝ} {x₀ : X}
    (hcluster : MapClusterPt g atTop (nlmcCenteredOrbit P f x₀)) :
    Tendsto (nlmcCenteredOrbit P f x₀) atTop (nhds g) ∧
      g x₀ = 0 ∧ ∃ c : ℝ, P g = fun x ↦ g x + c :=
  tendsto_nlmcCenteredOrbit_of_isConstAdditiveOn isNLMCDomain_univ (mapsTo_univ P Set.univ)
    (hmono.monotoneOn Set.univ) ((isCoordStrictMono_iff_on_univ P).1 hstrict)
    ((isConstAdditive_iff_on_univ P).1 hadd) trivial hcluster

/-- Global uniqueness on `X → ℝ`: under monotonicity, coordinatewise strict monotonicity, constant
additivity, and nonlinear connectedness, any two centered accumulation points `g₁` (at `x₁`) and
`g₂` (at `x₂`) are limits of their centered orbits and satisfy `g₂ y = g₁ y - g₁ x₂`. -/
theorem tendsto_nlmcCenteredOrbit_unique_of_isNLMCConnected [Finite X] [Nonempty X]
    {P : (X → ℝ) → (X → ℝ)} (hmono : Monotone P) (hstrict : IsCoordStrictMono P)
    (hadd : IsConstAdditive P) (hconn : IsNLMCConnected P) {f₁ f₂ g₁ g₂ : X → ℝ} {x₁ x₂ : X}
    (hcluster₁ : MapClusterPt g₁ atTop (nlmcCenteredOrbit P f₁ x₁))
    (hcluster₂ : MapClusterPt g₂ atTop (nlmcCenteredOrbit P f₂ x₂)) :
    Tendsto (nlmcCenteredOrbit P f₁ x₁) atTop (nhds g₁) ∧
      Tendsto (nlmcCenteredOrbit P f₂ x₂) atTop (nhds g₂) ∧
      g₂ = fun y ↦ g₁ y - g₁ x₂ :=
  tendsto_nlmcCenteredOrbit_unique_of_isNLMCConnectedOn isNLMCDomain_univ (mapsTo_univ P Set.univ)
    (hmono.monotoneOn Set.univ) ((isCoordStrictMono_iff_on_univ P).1 hstrict)
    ((isConstAdditive_iff_on_univ P).1 hadd) ((isNLMCConnected_iff_on_univ P).1 hconn)
    trivial trivial hcluster₁ hcluster₂

/-- On `Fin 2 → ℝ`, the uniformly connected constant-additive operator
`P u = ![(u 0 + u 1 - 1) / 2, (u 0 + u 1 + 1) / 2]` has distinct centered limits `![0, 1]` and
`![-1, 0]` at basepoints `0` and `1`, demonstrating the basepoint offset `-g x₂`. -/
theorem exists_finTwo_different_basepoint_limit :
    ∃ (P : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (f g₁ g₂ : Fin 2 → ℝ),
      Monotone P ∧ IsCoordStrictMono P ∧ IsConstAdditive P ∧ IsSupNonexpansive P ∧
      IsNLMCUniformConnected P ∧
      Tendsto (nlmcCenteredOrbit P f 0) atTop (nhds g₁) ∧
      Tendsto (nlmcCenteredOrbit P f 1) atTop (nhds g₂) ∧
      g₁ ≠ g₂ := by
  let P : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u i ↦
    if i = 0 then (u 0 + u 1 - 1) / 2 else (u 0 + u 1 + 1) / 2
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let g₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
  have hmono : Monotone P := fun u v huv i ↦ by
    have := huv 0; have := huv 1; fin_cases i <;> dsimp [P] <;> linarith
  have hstrict : IsCoordStrictMono P := fun f' g' hgf x hx ↦ by
    have := hgf 0; have := hgf 1; fin_cases x <;> dsimp [P] at hx ⊢ <;> linarith
  have hadd : IsConstAdditive P := fun u c ↦ by ext i; fin_cases i <;> dsimp [P] <;> ring
  have huconn : IsNLMCUniformConnected P := ⟨1, 1 / 2, Nat.one_pos, by norm_num,
    fun f' g' x δ _ hgf hgx y ↦ by
      simp only [Function.iterate_one]; have := hgf 0; have := hgf 1
      fin_cases x <;> fin_cases y <;> dsimp [P] at hgx ⊢ <;> linarith⟩
  have hPf : P f = f := by ext i; fin_cases i <;> simp [P, f]
  have hiter : ∀ n : ℕ, P^[n] f = f := fun n ↦ by
    induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, hPf]
  have hc0 : nlmcCenteredOrbit P f 0 = fun _ ↦ f := by
    ext n i; rw [nlmcCenteredOrbit_apply, hiter n]; fin_cases i <;> simp [f]
  have hc1 : nlmcCenteredOrbit P f 1 = fun _ ↦ g₂ := by
    ext n i; rw [nlmcCenteredOrbit_apply, hiter n]; fin_cases i <;> simp [f, g₂]
  refine ⟨P, f, f, g₂, hmono, hstrict, hadd,
    isSupNonexpansive_of_monotone_isConstAdditive hmono hadd, huconn, ?_, ?_,
    fun heq ↦ by have := congr_fun heq 0; simp [f, g₂] at this⟩
  · rw [hc0]; exact tendsto_const_nhds
  · rw [hc1]; exact tendsto_const_nhds

end ConstAdditiveConvergence

end PaperLib.Dynamics
