module

public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import PaperLib.Dynamics.Flow.TrajectoryEquiv
public import TauCeti.Topology.Instances.AddCircle.Flow

import Mathlib.Dynamics.TopologicalEntropy.Subset
import PaperLib.Dynamics.TopologicalEntropy.IterateProduct
import PaperLib.Dynamics.TopologicalEntropy.Metric

/-!
# Continuous-Time Bowen Spanning Entropy and Time-$1$ Coincidence

This module develops continuous-time Bowen spanning topological entropy in `ℝ≥0∞` for continuous
$\mathbb{R}$-flows (`Flow ℝ X`) on pseudometric and metric spaces, proves the Time-$1$ Coincidence
Theorem identifying continuous-time flow entropy with discrete-time `Dynamics.coverEntropy` of the
time-$1$ map $\varphi_1$, and establishes subset monotonicity, finite-union max calculus,
stationary-set vanishing, equicontinuous vanishing, and Bowen's nonwandering concentration theorem
$h(\varphi) = h(\varphi, \Omega(\varphi))$.

## Main definitions

* `PaperLib.Flow.IsClosedFlowSpanning`, `PaperLib.Flow.flowSpanCard`: closed
  $(t, \varepsilon)$-spanning subsets of $K \subseteq X$ and minimal spanning cardinality
  $r_\varphi(t, \varepsilon, K) \in \mathbb{N}$.
* `PaperLib.Flow.topEntropyAt`, `PaperLib.Flow.topEntropyOn`, `PaperLib.Flow.topEntropy`:
  continuous-time Bowen spanning topological entropy in `ℝ≥0∞`.

## Main results

* `PaperLib.Flow.exists_finset_isClosedFlowSpanning_of_isCompact`,
  `PaperLib.Flow.flowSpanCard_pos_of_isCompact_nonempty`, `PaperLib.Flow.flowSpanCard_le_card`,
  `PaperLib.Flow.flowSpanCard_mono_time`, `PaperLib.Flow.flowSpanCard_anti_eps`: existence,
  positivity, cardinality upper bound, time monotonicity, and scale antitonicity of
  `PaperLib.Flow.flowSpanCard`.
* `PaperLib.Flow.antitoneOn_topEntropyAt`, `PaperLib.Flow.tendsto_topEntropyAt_nhdsGT_zero`,
  `PaperLib.Flow.topEntropyAt_eq_zero_of_forall_flowSpanCard_le`: scale antitonicity, right-hand
  limit $\lim_{\varepsilon \to 0^+}$ coincidence, and bounded-cardinality vanishing.
* `PaperLib.Flow.topEntropyOn_eq_toENNReal_coverEntropy`,
  `PaperLib.Flow.topEntropy_eq_toENNReal_coverEntropy_univ`: the Time-$1$ Coincidence Theorem
  $h(\varphi, K) = h_{\mathrm{top}}(\varphi_1, K)$ on compact subsets of compact pseudometric
  spaces.
* `PaperLib.Flow.topEntropyOn_mono`, `PaperLib.Flow.topEntropyOn_union`,
  `PaperLib.Flow.topEntropyOn_subset_stationarySet`, `PaperLib.Flow.topEntropyOn_stationarySet`,
  `PaperLib.Flow.topEntropy_eq_zero_of_forall_dist_le`,
  `PaperLib.Flow.topEntropy_eq_nonWanderingSet`: entropy calculus, stationary and equicontinuous
  vanishing, and nonwandering concentration on compact metric spaces.
* `PaperLib.Flow.topEntropy_id`, `PaperLib.Flow.topEntropy_translationFlow_one`,
  `PaperLib.Flow.flowSpanCard_translationFlow_one_pos`: concrete zero-entropy and non-vacuity
  witnesses on `Flow.id ℝ X` and `AddCircle.translationFlow (1 : ℝ)`.

## References

* R. Bowen, *Entropy for group endomorphisms and homogeneous spaces*, Trans. Amer. Math. Soc.
  153 (1971), 401–414, `doi:10.1090/s0002-9947-1971-0274707-x`.
* P. Walters, *An Introduction to Ergodic Theory*, Springer, New York (1982),
  `doi:10.1007/978-1-4612-5775-2`.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press (1995), `doi:10.1017/cbo9780511809187`.
-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace PaperLib.Flow

open _root_.Flow

/-! ### Closed $(t, \varepsilon)$-spanning sets and minimal spanning cardinality -/

section FlowSpanning

variable {X : Type*} [PseudoMetricSpace X] (φ : _root_.Flow ℝ X)

/-- A subset $F \subseteq X$ is a closed $(t, \varepsilon)$-spanning set for $K \subseteq X$ along
a continuous $\mathbb{R}$-flow $\varphi$ if $F \subseteq K$ and for every $y \in K$ there exists
$x \in F$ such that $d(\varphi_s(x), \varphi_s(y)) \le \varepsilon$ for all $s \in [0, t]$. -/
def IsClosedFlowSpanning (t ε : ℝ) (K F : Set X) : Prop :=
  F ⊆ K ∧ ∀ y ∈ K, ∃ x ∈ F, ∀ s ∈ Set.Icc 0 t, dist (φ s x) (φ s y) ≤ ε

/-- Definitional unfolding of `PaperLib.Flow.IsClosedFlowSpanning`. -/
lemma isClosedFlowSpanning_def (t ε : ℝ) (K F : Set X) :
    IsClosedFlowSpanning φ t ε K F =
      (F ⊆ K ∧ ∀ y ∈ K, ∃ x ∈ F, ∀ s ∈ Set.Icc 0 t, dist (φ s x) (φ s y) ≤ ε) := by rfl

/-- Characterization of `PaperLib.Flow.IsClosedFlowSpanning`. -/
@[grind =]
lemma isClosedFlowSpanning_iff {φ : _root_.Flow ℝ X} {t ε : ℝ} {K F : Set X} :
    IsClosedFlowSpanning φ t ε K F ↔
      F ⊆ K ∧ ∀ y ∈ K, ∃ x ∈ F, ∀ s ∈ Set.Icc 0 t, dist (φ s x) (φ s y) ≤ ε := Iff.rfl

/-- Minimal cardinality $r_\varphi(t, \varepsilon, K) \in \mathbb{N}$ of a finite closed
$(t, \varepsilon)$-spanning subset $F \subseteq K$ along $\varphi$. -/
noncomputable def flowSpanCard (t ε : ℝ) (K : Set X) : ℕ :=
  sInf {n : ℕ | ∃ F : Finset X, IsClosedFlowSpanning φ t ε K (F : Set X) ∧ F.card = n}

/-- Definitional unfolding of `PaperLib.Flow.flowSpanCard`. -/
lemma flowSpanCard_def (t ε : ℝ) (K : Set X) :
    flowSpanCard φ t ε K =
      sInf {n : ℕ | ∃ F : Finset X, IsClosedFlowSpanning φ t ε K (F : Set X) ∧ F.card = n} := by
  rfl

/-- The minimal spanning cardinality of the empty set vanishes. -/
@[simp]
theorem flowSpanCard_empty (t ε : ℝ) : flowSpanCard φ t ε ∅ = 0 := by
  rw [flowSpanCard_def, Nat.sInf_eq_zero]
  exact Or.inl ⟨∅, isClosedFlowSpanning_iff.mpr ⟨by simp, by simp⟩, Finset.card_empty⟩

private lemma isOpen_openFlowBowenBall (M : ℝ) (x : X) (ε : ℝ) :
    IsOpen {y : X | ∀ s ∈ Set.Icc (0 : ℝ) M, dist (φ s x) (φ s y) < ε} := by
  rw [isOpen_iff_mem_nhds]
  intro y₀ hy₀
  let U : Set (ℝ × X) := {p : ℝ × X | dist (φ p.1 x) (φ p.1 p.2) < ε}
  have hUo : IsOpen U := isOpen_lt
    ((φ.continuous continuous_fst continuous_const).dist
      (φ.continuous continuous_fst continuous_snd))
    continuous_const
  have hprod : ∀ s : ℝ, ∃ A : Set ℝ, ∃ B : Set X, IsOpen A ∧ IsOpen B ∧
      (s ∈ Set.Icc (0 : ℝ) M → s ∈ A ∧ y₀ ∈ B ∧ A ×ˢ B ⊆ U) := fun s ↦ by
    by_cases hs : s ∈ Set.Icc (0 : ℝ) M
    · obtain ⟨A, B, hAo, hBo, hsA, hyB, hAB⟩ := isOpen_prod_iff.mp hUo s y₀ (hy₀ s hs)
      exact ⟨A, B, hAo, hBo, fun _ ↦ ⟨hsA, hyB, hAB⟩⟩
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, fun h ↦ False.elim (hs h)⟩
  choose A B hAo hBo hAB using hprod
  obtain ⟨S, hSIcc, hSfin, hcov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun s _ ↦ hAo s) (fun s hs ↦ mem_biUnion hs (hAB s hs).1)
  have hnhds : (⋂ s ∈ hSfin.toFinset, B s) ∈ 𝓝 y₀ :=
    (Filter.biInter_finset_mem hSfin.toFinset).mpr fun s hs ↦
      (hBo s).mem_nhds (hAB s (hSIcc (hSfin.mem_toFinset.mp hs))).2.1
  filter_upwards [hnhds] with y hy s hs
  obtain ⟨s₁, hs₁S, hss₁⟩ := mem_iUnion₂.mp (hcov hs)
  have hp : (s, y) ∈ A s₁ ×ˢ B s₁ := ⟨hss₁, mem_iInter₂.mp hy s₁ (hSfin.mem_toFinset.mpr hs₁S)⟩
  exact (hAB s₁ (hSIcc hs₁S)).2.2 hp

/-- Every compact subset $K \subseteq X$ admits a finite closed $(t, \varepsilon)$-spanning subset
whenever $\varepsilon > 0$. -/
theorem exists_finset_isClosedFlowSpanning_of_isCompact {t ε : ℝ} {K : Set X}
    (hK : IsCompact K) (hε : 0 < ε) :
    ∃ F : Finset X, IsClosedFlowSpanning φ t ε K (F : Set X) := by
  let B : X → Set X := fun x ↦ {y : X | ∀ s ∈ Set.Icc (0 : ℝ) (max t 0), dist (φ s x) (φ s y) < ε}
  have hcov_all : K ⊆ ⋃ x ∈ K, B x := fun x hx ↦
    mem_biUnion hx fun s _ ↦ by simpa only [dist_self] using hε
  obtain ⟨S, hSK, hSfin, hScov⟩ :=
    hK.elim_finite_subcover_image (fun x _ ↦ isOpen_openFlowBowenBall φ (max t 0) x ε) hcov_all
  refine ⟨hSfin.toFinset, fun x hx ↦ hSK (hSfin.mem_toFinset.mp hx), fun y hy ↦ ?_⟩
  obtain ⟨x, hxS, hyB⟩ := mem_iUnion₂.mp (hScov hy)
  refine ⟨x, hSfin.mem_toFinset.mpr hxS, fun s hs ↦ ?_⟩
  exact (hyB s ⟨hs.1, hs.2.trans (le_max_left t 0)⟩).le

/-- Every finite closed $(t, \varepsilon)$-spanning subset $F$ of $K$ bounds
`PaperLib.Flow.flowSpanCard` above by `F.card`. -/
theorem flowSpanCard_le_card {t ε : ℝ} {K : Set X} {F : Finset X}
    (hF : IsClosedFlowSpanning φ t ε K (F : Set X)) :
    flowSpanCard φ t ε K ≤ F.card :=
  Nat.sInf_le ⟨F, hF, rfl⟩

private lemma exists_finset_isClosedFlowSpanning_card_eq {t ε : ℝ} {K : Set X}
    (hK : IsCompact K) (hε : 0 < ε) :
    ∃ F : Finset X, IsClosedFlowSpanning φ t ε K (F : Set X) ∧ F.card = flowSpanCard φ t ε K := by
  obtain ⟨F₀, hF₀⟩ := exists_finset_isClosedFlowSpanning_of_isCompact φ hK hε
  exact Nat.sInf_mem (s := {n : ℕ | ∃ F : Finset X,
    IsClosedFlowSpanning φ t ε K (F : Set X) ∧ F.card = n}) ⟨F₀.card, F₀, hF₀, rfl⟩

/-- On a nonempty compact subset $K \subseteq X$ with $\varepsilon > 0$, the minimal spanning
cardinality satisfies $1 \le r_\varphi(t, \varepsilon, K)$. -/
theorem flowSpanCard_pos_of_isCompact_nonempty {t ε : ℝ} {K : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty) (hε : 0 < ε) :
    1 ≤ flowSpanCard φ t ε K := by
  obtain ⟨F, hF, hcard⟩ := exists_finset_isClosedFlowSpanning_card_eq φ hK hε
  rw [← hcard]
  obtain ⟨y, hy⟩ := hKne
  obtain ⟨x, hxF, _⟩ := hF.2 y hy
  exact Finset.card_pos.mpr ⟨x, Finset.mem_coe.mp hxF⟩

/-- Monotonicity of `PaperLib.Flow.flowSpanCard` in the time horizon $t_1 \le t_2$ for compact $K$
and $\varepsilon > 0$. -/
theorem flowSpanCard_mono_time {t₁ t₂ ε : ℝ} {K : Set X}
    (ht : t₁ ≤ t₂) (hK : IsCompact K) (hε : 0 < ε) :
    flowSpanCard φ t₁ ε K ≤ flowSpanCard φ t₂ ε K := by
  obtain ⟨F, hF, hcard⟩ := exists_finset_isClosedFlowSpanning_card_eq φ (t := t₂) hK hε
  rw [← hcard]
  refine flowSpanCard_le_card φ ⟨hF.1, fun y hy ↦ ?_⟩
  obtain ⟨x, hxF, hxy⟩ := hF.2 y hy
  exact ⟨x, hxF, fun s hs ↦ hxy s ⟨hs.1, hs.2.trans ht⟩⟩

/-- Antitonicity of `PaperLib.Flow.flowSpanCard` in the scale $0 < \varepsilon_1 \le \varepsilon_2$
on any compact subset $K \subseteq X$. -/
theorem flowSpanCard_anti_eps {t ε₁ ε₂ : ℝ} {K : Set X}
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) (hK : IsCompact K) :
    flowSpanCard φ t ε₂ K ≤ flowSpanCard φ t ε₁ K := by
  obtain ⟨F, hF, hcard⟩ := exists_finset_isClosedFlowSpanning_card_eq φ (t := t) hK hε₁
  rw [← hcard]
  refine flowSpanCard_le_card φ ⟨hF.1, fun y hy ↦ ?_⟩
  obtain ⟨x, hxF, hxy⟩ := hF.2 y hy
  exact ⟨x, hxF, fun s hs ↦ (hxy s hs).trans hε⟩

end FlowSpanning

/-! ### Continuous-time spanning topological entropy in `ℝ≥0∞` -/

section FlowEntropyDefs

variable {X : Type*} [PseudoMetricSpace X] (φ : _root_.Flow ℝ X)

/-- Scale-$\varepsilon$ continuous-time spanning topological entropy of $\varphi$ on $K \subseteq X$
in `ℝ≥0∞`:
$$h_\varepsilon(\varphi, K) = \limsup_{t \to +\infty} \frac{\log r_\varphi(t, \varepsilon, K)}{t}.$$
-/
noncomputable def topEntropyAt (ε : ℝ) (K : Set X) : ℝ≥0∞ :=
  Filter.limsup
    (fun t : ℝ ↦ ENNReal.ofReal (Real.log (flowSpanCard φ t ε K : ℝ) / t)) Filter.atTop

/-- Definitional unfolding of `PaperLib.Flow.topEntropyAt`. -/
lemma topEntropyAt_def (ε : ℝ) (K : Set X) :
    topEntropyAt φ ε K =
      Filter.limsup
        (fun t : ℝ ↦ ENNReal.ofReal (Real.log (flowSpanCard φ t ε K : ℝ) / t))
        Filter.atTop := by rfl

/-- Continuous-time Bowen spanning topological entropy of $\varphi$ on $K \subseteq X$ in `ℝ≥0∞`:
$$h(\varphi, K) = \sup_{\varepsilon > 0} h_\varepsilon(\varphi, K).$$ -/
noncomputable def topEntropyOn (K : Set X) : ℝ≥0∞ :=
  ⨆ ε ∈ Set.Ioi (0 : ℝ), topEntropyAt φ ε K

/-- Definitional unfolding of `PaperLib.Flow.topEntropyOn`. -/
lemma topEntropyOn_def (K : Set X) :
    topEntropyOn φ K = ⨆ ε ∈ Set.Ioi (0 : ℝ), topEntropyAt φ ε K := by rfl

/-- Full-space continuous-time Bowen spanning topological entropy $h(\varphi) = h(\varphi, X)$ in
`ℝ≥0∞`. -/
noncomputable def topEntropy : ℝ≥0∞ :=
  topEntropyOn φ Set.univ

/-- Definitional unfolding of `PaperLib.Flow.topEntropy`. -/
lemma topEntropy_def : topEntropy φ = topEntropyOn φ Set.univ := by rfl

@[simp]
theorem topEntropyAt_empty (ε : ℝ) : topEntropyAt φ ε ∅ = 0 := by
  simp [topEntropyAt_def]

/-- The continuous-time spanning topological entropy of the empty set is `0`. -/
@[simp]
theorem topEntropyOn_empty : topEntropyOn φ ∅ = 0 := by
  simp [topEntropyOn_def]

/-- On a compact subset $K \subseteq X$, `ε ↦ topEntropyAt φ ε K` is antitone on `(0, ∞)`. -/
theorem antitoneOn_topEntropyAt {K : Set X} (hK : IsCompact K) :
    AntitoneOn (fun ε : ℝ ↦ topEntropyAt φ ε K) (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ _ hle
  dsimp only
  rw [topEntropyAt_def, topEntropyAt_def]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  refine ENNReal.ofReal_le_ofReal ?_
  refine div_le_div_of_nonneg_right ?_ ht.le
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · have hpos₂ : 0 < (flowSpanCard φ t ε₂ K : ℝ) :=
      Nat.cast_pos.mpr
        (flowSpanCard_pos_of_isCompact_nonempty φ hK hKne (hε₁.trans_le hle))
    exact Real.log_le_log hpos₂ (Nat.cast_le.mpr (flowSpanCard_anti_eps φ hε₁ hle hK))

/-- On a compact subset $K \subseteq X$, the right-hand limit $\lim_{\varepsilon \to 0^+}
h_\varepsilon(\varphi, K)$ equals `topEntropyOn φ K`. -/
theorem tendsto_topEntropyAt_nhdsGT_zero {K : Set X} (hK : IsCompact K) :
    Filter.Tendsto (fun ε : ℝ ↦ topEntropyAt φ ε K) (𝓝[>] 0) (𝓝 (topEntropyOn φ K)) := by
  have heq : topEntropyOn φ K = sSup ((fun ε : ℝ ↦ topEntropyAt φ ε K) '' Set.Ioi 0) := by
    rw [topEntropyOn_def, sSup_image]
  rw [heq]
  exact (antitoneOn_topEntropyAt φ hK).tendsto_nhdsGT (OrderTop.bddAbove _)

/-- Bounded-cardinality vanishing criterion: if $r_\varphi(t, \varepsilon, K) \le M$ for all
$t > 0$, then $h_\varepsilon(\varphi, K) = 0$. -/
theorem topEntropyAt_eq_zero_of_forall_flowSpanCard_le {ε : ℝ} {K : Set X} {M : ℕ}
    (hM : ∀ t : ℝ, 0 < t → flowSpanCard φ t ε K ≤ M) :
    topEntropyAt φ ε K = 0 := by
  refine le_antisymm ?_ bot_le
  have hlim_real :
      Tendsto (fun t : ℝ ↦ Real.log ((max M 1 : ℕ) : ℝ) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim_enn :
      Tendsto (fun t : ℝ ↦ ENNReal.ofReal (Real.log ((max M 1 : ℕ) : ℝ) / t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_real
  rw [topEntropyAt_def, ← hlim_enn.limsup_eq]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ ht.le)
  rcases Nat.eq_zero_or_pos (flowSpanCard φ t ε K) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast le_max_right M 1)
  · exact Real.log_le_log (Nat.cast_pos.mpr hpos)
      (Nat.cast_le.mpr ((hM t ht).trans (le_max_left M 1)))

end FlowEntropyDefs

/-! ### Time-$1$ Coincidence Theorem -/

section TimeOneCoincidence

private lemma iterate_time_one_eq {X : Type*} [TopologicalSpace X] (φ : _root_.Flow ℝ X)
    (k : ℕ) (x : X) :
    (φ 1)^[k] x = φ (k : ℝ) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← φ.map_add]
    push_cast
    rw [add_comm]

private lemma exists_delta_uniform_unit_interval {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (φ : _root_.Flow ℝ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : X, dist a b < 2 * δ →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, dist (φ u a) (φ u b) ≤ ε := by
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set X)) :=
    isCompact_Icc.prod isCompact_univ
  have huc : UniformContinuousOn (fun p : ℝ × X ↦ φ p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set X)) :=
    hK.uniformContinuousOn_of_continuous φ.cont'.continuousOn
  obtain ⟨η, hη, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨η / 2, half_pos hη, fun a b hab u hu ↦ ?_⟩
  have hlt : dist (u, a) (u, b) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    linarith
  exact (hdist (u, a) ⟨hu, trivial⟩ (u, b) ⟨hu, trivial⟩ hlt).le

private lemma flowSpanCard_le_of_isMetricSpanning_succ_floor {X : Type*} [PseudoMetricSpace X]
    (φ : _root_.Flow ℝ X) {K : Set X} {ε δ t : ℝ}
    (hδ : ∀ a b : X, dist a b < 2 * δ → ∀ u ∈ Set.Icc (0 : ℝ) 1, dist (φ u a) (φ u b) ≤ ε)
    {s : Finset X} (hs : Dynamics.IsMetricSpanning (φ 1) K (⌊t⌋₊ + 1) δ s) :
    flowSpanCard φ t ε K ≤ s.card := by
  classical
  let s' : Finset X := s.filter fun z ↦ (Dynamics.bowenBall (φ 1) (⌊t⌋₊ + 1) z δ ∩ K).Nonempty
  have hne : ∀ z ∈ s', (Dynamics.bowenBall (φ 1) (⌊t⌋₊ + 1) z δ ∩ K).Nonempty :=
    fun _ hz ↦ (Finset.mem_filter.mp hz).2
  let F : Finset X := s'.attach.image fun z ↦ (hne z.1 z.2).some
  have hFK : (F : Set X) ⊆ K := by
    rintro w hw
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    exact (hne z.1 z.2).some_mem.2
  have hspan : IsClosedFlowSpanning φ t ε K (F : Set X) := by
    refine ⟨hFK, fun y hy ↦ ?_⟩
    obtain ⟨z, hzs, hyz⟩ := hs y hy
    have hzs' : z ∈ s' := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hzs, ⟨y, hyz, hy⟩⟩
    let w := (hne z hzs').some
    have hw_ball : w ∈ Dynamics.bowenBall (φ 1) (⌊t⌋₊ + 1) z δ := (hne z hzs').some_mem.1
    have hwF : w ∈ (F : Set X) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨z, hzs'⟩, Finset.mem_attach _ _, rfl⟩)
    refine ⟨w, hwF, fun r hr ↦ ?_⟩
    let k : ℕ := ⌊r⌋₊
    have hk_le_r : (k : ℝ) ≤ r := Nat.floor_le hr.1
    have hr_lt_succ : r < (k : ℝ) + 1 := Nat.lt_floor_add_one r
    have hk_le_t : k ≤ ⌊t⌋₊ := Nat.floor_mono hr.2
    have hk_lt : k < ⌊t⌋₊ + 1 := Nat.lt_succ_of_le hk_le_t
    have hdist_k : dist (φ (k : ℝ) w) (φ (k : ℝ) y) < 2 * δ := by
      have hw_k : dist ((φ 1)^[k] w) ((φ 1)^[k] z) < δ :=
        Dynamics.mem_bowenBall_iff.mp hw_ball k hk_lt
      have hy_k : dist ((φ 1)^[k] y) ((φ 1)^[k] z) < δ :=
        Dynamics.mem_bowenBall_iff.mp hyz k hk_lt
      rw [← iterate_time_one_eq φ k w, ← iterate_time_one_eq φ k y]
      linarith [dist_triangle_right ((φ 1)^[k] w) ((φ 1)^[k] y) ((φ 1)^[k] z)]
    have hu : r - (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hk_le_r, by linarith⟩
    have hstep := hδ (φ (k : ℝ) w) (φ (k : ℝ) y) hdist_k (r - (k : ℝ)) hu
    rwa [← φ.map_add, ← φ.map_add, sub_add_cancel] at hstep
  calc flowSpanCard φ t ε K ≤ F.card := flowSpanCard_le_card φ hspan
    _ ≤ s'.card := Finset.card_image_le.trans (by simp)
    _ ≤ s.card := Finset.card_mono (Finset.filter_subset _ s)

private lemma flowSpanCard_le_metricSpanMincard_toNat {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (φ : _root_.Flow ℝ X) {K : Set X} (hK : IsCompact K) {ε δ t : ℝ}
    (hδ0 : 0 < δ)
    (hδ : ∀ a b : X, dist a b < 2 * δ → ∀ u ∈ Set.Icc (0 : ℝ) 1, dist (φ u a) (φ u b) ≤ ε) :
    (flowSpanCard φ t ε K : ℝ≥0∞) ≤
      (Dynamics.metricSpanMincard (φ 1) K (⌊t⌋₊ + 1) δ : ℝ≥0∞) := by
  have huc1 : UniformContinuous (φ 1) :=
    CompactSpace.uniformContinuous_of_continuous (φ.continuous_toFun 1)
  have huni : Dynamics.metricEntourage (X := X) δ ∈ uniformity X :=
    Metric.mem_uniformity_dist.mpr ⟨δ, hδ0, fun {_ _} h ↦ h⟩
  have hfin : Dynamics.metricSpanMincard (φ 1) K (⌊t⌋₊ + 1) δ < ⊤ := by
    rw [Dynamics.metricSpanMincard_eq_coverMincard]
    exact Dynamics.coverMincard_finite_of_isCompact_uniformContinuous hK huc1 huni (⌊t⌋₊ + 1)
  rw [Dynamics.metricSpanMincard_eq_coverMincard] at hfin ⊢
  obtain ⟨s, hs_cov, hs_card⟩ :=
    (Dynamics.coverMincard_finite_iff (φ 1) K (Dynamics.metricEntourage δ) (⌊t⌋₊ + 1)).mp hfin
  have hs_span : Dynamics.IsMetricSpanning (φ 1) K (⌊t⌋₊ + 1) δ s := by
    intro y hy
    obtain ⟨x, hxs, hxy⟩ := hs_cov hy
    refine ⟨x, hxs, fun k hk ↦ ?_⟩
    exact (Dynamics.mem_dynEntourage.mp hxy) k hk
  rw [← hs_card]
  exact_mod_cast flowSpanCard_le_of_isMetricSpanning_succ_floor φ hδ hs_span

private lemma topEntropyAt_le_toENNReal_coverEntropy {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (φ : _root_.Flow ℝ X) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    topEntropyAt φ ε K ≤ (Dynamics.coverEntropy (φ 1) K).toENNReal := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_delta_uniform_unit_interval φ hε
  have hcov_nonneg : 0 ≤ Dynamics.coverEntropy (φ 1) K :=
    Dynamics.coverEntropy_nonneg (φ 1) hKne
  rcases eq_top_or_lt_top (Dynamics.coverEntropy (φ 1) K) with htop | hlt_top
  · rw [htop, EReal.toENNReal_top]
    exact le_top
  lift Dynamics.coverEntropy (φ 1) K to ℝ using ⟨hlt_top.ne,
    (lt_of_lt_of_le EReal.bot_lt_zero hcov_nonneg).ne'⟩ with hval hhval
  have hval_nonneg : 0 ≤ hval := EReal.coe_nonneg.mp hcov_nonneg
  rw [EReal.real_coe_toENNReal]
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hη_real : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  let β : ℝ := hval + (η : ℝ) / 2
  have hlt_β : ExpGrowth.expGrowthSup
      (fun n ↦ (Dynamics.metricSpanMincard (φ 1) K n δ : ℝ≥0∞)) < (β : EReal) := by
    have hle_cov : ExpGrowth.expGrowthSup
        (fun n ↦ (Dynamics.metricSpanMincard (φ 1) K n δ : ℝ≥0∞)) ≤ (hval : EReal) := by
      have huni : Dynamics.metricEntourage (X := X) δ ∈ uniformity X :=
        Metric.mem_uniformity_dist.mpr ⟨δ, hδ0, fun {_ _} h ↦ h⟩
      have h1 := Dynamics.coverEntropyEntourage_le_coverEntropy (φ 1) K huni
      rw [← hhval] at h1
      simpa only [Dynamics.coverEntropyEntourage, Dynamics.metricSpanMincard_eq_coverMincard]
        using h1
    exact hle_cov.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp [β]; linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ExpGrowth.eventually_le_exp hlt_β)
  have hlim : Tendsto (fun t : ℝ ↦ β * (((⌊t⌋₊ + 1 : ℕ) : ℝ) / t)) atTop (𝓝 (β * 1)) := by
    refine tendsto_const_nhds.mul ?_
    have h1 : Tendsto (fun t : ℝ ↦ 1 + (1 : ℝ) / t) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have h2 : Tendsto (fun t : ℝ ↦ 1 - (1 : ℝ) / t) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1
    rw [sub_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hsub : 1 - (1 : ℝ) / t = (t - 1) / t := by field_simp [ht.ne']
      rw [hsub]
      refine div_le_div_of_nonneg_right ?_ ht.le
      have := Nat.lt_floor_add_one t
      push_cast; linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hadd : 1 + (1 : ℝ) / t = (t + 1) / t := by field_simp [ht.ne']
      rw [hadd]
      refine div_le_div_of_nonneg_right ?_ ht.le
      have := Nat.floor_le ht.le
      push_cast; linarith
  rw [mul_one] at hlim
  have hev_t : ∀ᶠ t : ℝ in atTop,
      ENNReal.ofReal (Real.log (flowSpanCard φ t ε K : ℝ) / t) ≤
        ENNReal.ofReal (hval + (η : ℝ)) := by
    have hev_N : ∀ᶠ t : ℝ in atTop, N₀ ≤ ⌊t⌋₊ + 1 := by
      filter_upwards [eventually_ge_atTop (N₀ : ℝ)] with t ht
      have h0 : 0 ≤ t := (Nat.cast_nonneg N₀).trans ht
      exact (Nat.le_floor_iff h0).mpr ht |>.trans (Nat.le_succ _)
    have hev_rat : ∀ᶠ t : ℝ in atTop, β * (((⌊t⌋₊ + 1 : ℕ) : ℝ) / t) < hval + (η : ℝ) :=
      hlim.eventually (gt_mem_nhds (by dsimp [β]; linarith))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_N, hev_rat] with t ht hNt hrat
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard_enn : (flowSpanCard φ t ε K : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (β * ((⌊t⌋₊ + 1 : ℕ) : ℝ))) := by
      have hb1 := flowSpanCard_le_metricSpanMincard_toNat (t := t) φ hK hδ0 hδ
      have hb2 := hN₀ (⌊t⌋₊ + 1) hNt
      simpa only [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] using hb1.trans hb2
    have hcard_real :
        (flowSpanCard φ t ε K : ℝ) ≤ Real.exp (β * ((⌊t⌋₊ + 1 : ℕ) : ℝ)) := by
      rwa [← ENNReal.ofReal_natCast,
        ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)] at hcard_enn
    have hlog_le : Real.log (flowSpanCard φ t ε K : ℝ) ≤ β * ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
      have hpos : 0 < (flowSpanCard φ t ε K : ℝ) :=
        Nat.cast_pos.mpr (flowSpanCard_pos_of_isCompact_nonempty φ hK hKne hε)
      exact (Real.log_le_iff_le_exp hpos).mpr hcard_real
    calc Real.log (flowSpanCard φ t ε K : ℝ) / t
        ≤ (β * ((⌊t⌋₊ + 1 : ℕ) : ℝ)) / t := div_le_div_of_nonneg_right hlog_le ht.le
      _ = β * (((⌊t⌋₊ + 1 : ℕ) : ℝ) / t) := mul_div_assoc _ _ _
      _ ≤ hval + (η : ℝ) := hrat.le
  rw [topEntropyAt_def]
  calc Filter.limsup
        (fun t : ℝ ↦ ENNReal.ofReal (Real.log (flowSpanCard φ t ε K : ℝ) / t)) atTop
      ≤ Filter.limsup (fun _ : ℝ ↦ ENNReal.ofReal (hval + (η : ℝ))) atTop :=
          Filter.limsup_le_limsup hev_t
    _ = ENNReal.ofReal (hval + (η : ℝ)) := Filter.limsup_const _
    _ = ENNReal.ofReal hval + ENNReal.ofReal (η : ℝ) :=
          ENNReal.ofReal_add hval_nonneg hη_real.le
    _ = ENNReal.ofReal hval + η := by simp

private lemma metricSpanMincard_le_flowSpanCard_half {X : Type*} [PseudoMetricSpace X]
    (φ : _root_.Flow ℝ X) {K : Set X} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Dynamics.metricSpanMincard (φ 1) K (n + 1) δ ≤
      (flowSpanCard φ (n : ℝ) (δ / 2) K : ℕ∞) := by
  obtain ⟨F, hF, hcard⟩ :=
    exists_finset_isClosedFlowSpanning_card_eq φ (t := (n : ℝ)) hK (half_pos hδ)
  rw [← hcard]
  have hspan : Dynamics.IsMetricSpanning (φ 1) K (n + 1) δ F := by
    intro y hy
    obtain ⟨x, hxF, hxy⟩ := hF.2 y hy
    refine ⟨x, hxF, fun k hk ↦ ?_⟩
    rw [iterate_time_one_eq φ k y, iterate_time_one_eq φ k x, dist_comm]
    have hk_mem : (k : ℝ) ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
      ⟨Nat.cast_nonneg k, Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk)⟩
    exact (hxy (k : ℝ) hk_mem).trans_lt (half_lt_self hδ)
  exact iInf₂_le F hspan

private lemma ereal_coe_limsup_ennreal_le {α : Type*} {l : Filter α} [NeBot l] (u : α → ℝ≥0∞) :
    Filter.limsup (fun a ↦ (u a : EReal)) l ≤ ((Filter.limsup u l : ℝ≥0∞) : EReal) := by
  rcases eq_top_or_lt_top (Filter.limsup u l) with htop | hlt
  · rw [htop, EReal.coe_ennreal_top]
    exact le_top
  lift Filter.limsup u l to NNReal using hlt.ne with r hr
  have hc : (((r : ℝ≥0∞) : EReal)) = ((r : ℝ) : EReal) := EReal.coe_nnreal_eq_coe_real r
  rcases eq_top_or_lt_top (Filter.limsup (fun a ↦ (u a : EReal)) l) with htop' | hlt'
  · exfalso
    have hlt_enn : Filter.limsup u l < ((r : ℝ≥0∞) + 1) := by
      rw [← hr]
      exact ENNReal.lt_add_right hlt.ne one_ne_zero
    have hev : ∀ᶠ a in l, (u a : EReal) ≤ (((r : ℝ) + 1 : ℝ) : EReal) := by
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt_enn] with a ha
      have ha' := EReal.coe_ennreal_le_coe_ennreal_iff.mpr ha.le
      rwa [EReal.coe_ennreal_add, hc, EReal.coe_ennreal_one, ← EReal.coe_one,
        ← EReal.coe_add] at ha'
    have hle := Filter.limsup_le_of_le (by isBoundedDefault) hev
    rw [htop'] at hle
    exact (EReal.coe_lt_top ((r : ℝ) + 1)).not_ge hle
  have hnonneg : 0 ≤ Filter.limsup (fun a ↦ (u a : EReal)) l := by
    rw [← Filter.limsup_const (f := l) (0 : EReal)]
    exact Filter.limsup_le_limsup
      (Filter.Eventually.of_forall fun a ↦ EReal.coe_ennreal_nonneg (u a))
  lift Filter.limsup (fun a ↦ (u a : EReal)) l to ℝ using
    ⟨hlt'.ne, (lt_of_lt_of_le EReal.bot_lt_zero hnonneg).ne'⟩ with s hs
  rw [hc, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt_enn : Filter.limsup u l < ((r : ℝ≥0∞) + ENNReal.ofReal (ε / 2)) := by
    rw [← hr]
    exact ENNReal.lt_add_right hlt.ne (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  have hev : ∀ᶠ a in l, (u a : EReal) ≤ (((r : ℝ) + ε : ℝ) : EReal) := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt_enn] with a ha
    have ha' := EReal.coe_ennreal_le_coe_ennreal_iff.mpr ha.le
    refine ha'.trans ?_
    rw [EReal.coe_ennreal_add, hc, EReal.coe_ennreal_ofReal, max_eq_left (half_pos hε).le,
      ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hle := Filter.limsup_le_of_le (by isBoundedDefault) hev
  rw [← hs] at hle
  exact EReal.coe_le_coe_iff.mp hle

private lemma toENNReal_coverEntropy_le_topEntropyOn {X : Type*} [PseudoMetricSpace X]
    (φ : _root_.Flow ℝ X) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) :
    (Dynamics.coverEntropy (φ 1) K).toENNReal ≤ topEntropyOn φ K := by
  have hcov_nonneg : 0 ≤ Dynamics.coverEntropy (φ 1) K :=
    Dynamics.coverEntropy_nonneg (φ 1) hKne
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal hcov_nonneg,
    Dynamics.coverEntropy_eq_sSup_metricSpan, sSup_image]
  refine iSup₂_le fun δ hδ ↦ ?_
  have hmono_span : Monotone fun n : ℕ ↦ (Dynamics.metricSpanMincard (φ 1) K n δ : ℝ≥0∞) := by
    intro a b hab
    dsimp only
    rw [Dynamics.metricSpanMincard_eq_coverMincard, Dynamics.metricSpanMincard_eq_coverMincard]
    exact ENat.toENNReal_mono (Dynamics.coverMincard_monotone_time (φ 1) K _ hab)
  rw [← ExpGrowth.Monotone.expGrowthSup_add_const hmono_span 1]
  have hle_seq : ∀ᶠ n : ℕ in atTop,
      ENNReal.log (Dynamics.metricSpanMincard (φ 1) K (n + 1) δ : ℝ≥0∞) / (n : EReal) ≤
        ((ENNReal.ofReal
          (Real.log (flowSpanCard φ (n : ℝ) (δ / 2) K : ℝ) / (n : ℝ)) : ℝ≥0∞) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcard_le : (Dynamics.metricSpanMincard (φ 1) K (n + 1) δ : ℝ≥0∞) ≤
        (flowSpanCard φ (n : ℝ) (δ / 2) K : ℝ≥0∞) :=
      ENat.toENNReal_mono (metricSpanMincard_le_flowSpanCard_half φ hK hδ n)
    have h1_le : 1 ≤ flowSpanCard φ (n : ℝ) (δ / 2) K :=
      flowSpanCard_pos_of_isCompact_nonempty φ hK hKne (half_pos hδ)
    have hlog_eq : ENNReal.log (flowSpanCard φ (n : ℝ) (δ / 2) K : ℝ≥0∞) =
        (Real.log (flowSpanCard φ (n : ℝ) (δ / 2) K : ℝ) : EReal) := by
      rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr h1_le)]
    have hdiv_nonneg : 0 ≤ Real.log (flowSpanCard φ (n : ℝ) (δ / 2) K : ℝ) / (n : ℝ) :=
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr h1_le)) hn_pos.le
    calc ENNReal.log (Dynamics.metricSpanMincard (φ 1) K (n + 1) δ : ℝ≥0∞) / (n : EReal)
        ≤ ENNReal.log (flowSpanCard φ (n : ℝ) (δ / 2) K : ℝ≥0∞) / (n : EReal) :=
          EReal.monotone_div_right_of_nonneg n.cast_nonneg' (ENNReal.log_monotone hcard_le)
      _ = ((Real.log (flowSpanCard φ (n : ℝ) (δ / 2) K : ℝ) / (n : ℝ) : ℝ) : EReal) := by
          rw [hlog_eq, ← EReal.coe_natCast, EReal.coe_div]
      _ = ((ENNReal.ofReal
            (Real.log (flowSpanCard φ (n : ℝ) (δ / 2) K : ℝ) / (n : ℝ)) : ℝ≥0∞) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hdiv_nonneg]
  let g : ℝ → ℝ≥0∞ :=
    fun t ↦ ENNReal.ofReal (Real.log (flowSpanCard φ t (δ / 2) K : ℝ) / t)
  have h1 : ExpGrowth.expGrowthSup
      (fun n ↦ (Dynamics.metricSpanMincard (φ 1) K (n + 1) δ : ℝ≥0∞)) ≤
      Filter.limsup (fun n : ℕ ↦ (g (n : ℝ) : EReal)) atTop :=
    Filter.limsup_le_limsup hle_seq
  have h2 : Filter.limsup (fun n : ℕ ↦ (g (n : ℝ) : EReal)) atTop ≤
      ((Filter.limsup (g ∘ Nat.cast) atTop : ℝ≥0∞) : EReal) :=
    ereal_coe_limsup_ennreal_le (g ∘ Nat.cast)
  have h3 : Filter.limsup (g ∘ Nat.cast) atTop ≤ Filter.limsup g atTop :=
    tendsto_natCast_atTop_atTop.limsup_comp_le_limsup
  have h4 : Filter.limsup g atTop ≤ topEntropyOn φ K := by
    rw [topEntropyOn_def]
    exact le_iSup₂ (f := fun ε (_ : ε ∈ Set.Ioi (0 : ℝ)) ↦ topEntropyAt φ ε K) (δ / 2) (half_pos hδ)
  exact h1.trans (h2.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (h3.trans h4)))

/-- **Time-$1$ Coincidence Theorem**: on any compact pseudometric space $X$, for every continuous
$\mathbb{R}$-flow $\varphi$ and every compact subset $K \subseteq X$, the continuous-time Bowen
spanning topological entropy `topEntropyOn φ K` equals
`(Dynamics.coverEntropy (φ 1) K).toENNReal`. -/
theorem topEntropyOn_eq_toENNReal_coverEntropy {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (φ : _root_.Flow ℝ X) {K : Set X} (hK : IsCompact K) :
    topEntropyOn φ K = (Dynamics.coverEntropy (φ 1) K).toENNReal := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [topEntropyOn_empty φ, Dynamics.coverEntropy_empty, EReal.toENNReal_bot]
  · refine le_antisymm ?_ (toENNReal_coverEntropy_le_topEntropyOn φ hK hKne)
    rw [topEntropyOn_def]
    exact iSup₂_le fun ε hε ↦ topEntropyAt_le_toENNReal_coverEntropy φ hK hKne hε

/-- Full-space specialization of the Time-$1$ Coincidence Theorem:
$h(\varphi) = h_{\mathrm{top}}(\varphi_1, X)$ in `ℝ≥0∞`. -/
theorem topEntropy_eq_toENNReal_coverEntropy_univ {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (φ : _root_.Flow ℝ X) :
    topEntropy φ = (Dynamics.coverEntropy (φ 1) Set.univ).toENNReal :=
  topEntropyOn_eq_toENNReal_coverEntropy φ isCompact_univ

end TimeOneCoincidence

/-! ### Entropy calculus, stationary and equicontinuous vanishing, and nonwandering concentration -/

private lemma discrete_nonwanderingSet_time_one_subset {X : Type*} [TopologicalSpace X]
    [T2Space X] (φ : _root_.Flow ℝ X) :
    Dynamics.nonwanderingSet (φ 1) ⊆ φ.nonWanderingSet := by
  intro p hp
  rw [Dynamics.mem_nonwanderingSet_iff] at hp
  rw [mem_nonWanderingSet_iff_forall_exists_pos]
  intro V hV T _
  obtain ⟨U, hUV, hUo, hpU⟩ := mem_nhds_iff.mp hV
  let N : ℕ := ⌊T⌋₊ + 1
  have hNT : T < (N : ℝ) := by
    dsimp [N]
    push_cast
    exact Nat.lt_floor_add_one T
  by_cases hper : ∃ k ∈ Set.Icc 1 N, (φ 1)^[k] p = p
  · obtain ⟨k, ⟨hk1, _⟩, hk_eq⟩ := hper
    have hp_per : φ (k : ℝ) p = p := by rwa [← iterate_time_one_eq φ k p]
    have hmul_per : φ ((N : ℝ) * (k : ℝ)) p = p := by
      have hmem : N • (k : ℝ) ∈ φ.periods p :=
        (φ.periods p).nsmul_mem (φ.mem_periods.mpr hp_per) N
      simpa [nsmul_eq_mul, mem_periods] using hmem
    have hgt : T < (N : ℝ) * (k : ℝ) := by
      have hk_ge_one : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
      calc T < (N : ℝ) := hNT
        _ = (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N : ℝ) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hk_ge_one (Nat.cast_nonneg N)
    exact ⟨(N : ℝ) * (k : ℝ), hgt, p, ⟨p, hUV hpU, hmul_per⟩, hUV hpU⟩
  · push Not at hper
    have hex_pair : ∀ k ∈ Finset.Icc 1 N,
        ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ p ∈ A ∧ (φ 1)^[k] p ∈ B ∧ Disjoint A B := by
      intro k hk
      obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
      obtain ⟨A, B, hAo, hBo, hpA, hkpB, hdisj⟩ := t2_separation (hper k ⟨hk1, hkN⟩).symm
      exact ⟨A, B, hAo, hBo, hpA, hkpB, hdisj⟩
    choose! A B hAo hBo hpA hkpB hdisj using hex_pair
    let W : Set X :=
      U ∩ ⋂ k ∈ Finset.Icc 1 N, (A k ∩ ((φ 1)^[k] ⁻¹' B k))
    have hWo : IsOpen W := hUo.inter <| isOpen_biInter_finset fun k hk ↦
      (hAo k hk).inter ((hBo k hk).preimage ((φ.continuous_toFun 1).iterate k))
    have hpW : p ∈ W := ⟨hpU, mem_iInter₂.mpr fun k hk ↦ ⟨hpA k hk, hkpB k hk⟩⟩
    obtain ⟨n, hn1, z, hzW, hnzW⟩ :=
      Dynamics.isNonwanderingPt_iff.mp hp W (hWo.mem_nhds hpW)
    have hn_gt_N : N < n := by
      by_contra hle
      have hk_mem : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hn1, Nat.not_lt.mp hle⟩
      have hzB : (φ 1)^[n] z ∈ B n := (mem_iInter₂.mp hzW.2 n hk_mem).2
      have hzA : (φ 1)^[n] z ∈ A n := (mem_iInter₂.mp hnzW.2 n hk_mem).1
      exact Set.disjoint_left.mp (hdisj n hk_mem) hzA hzB
    have hgt : T < (n : ℝ) := hNT.trans (Nat.cast_lt.mpr hn_gt_N)
    refine ⟨(n : ℝ), hgt, φ (n : ℝ) z, ⟨z, hUV hzW.1, rfl⟩, ?_⟩
    rw [← iterate_time_one_eq φ n z]
    exact hUV hnzW.1

section StationarySubsetVanishing

variable {X : Type*} [PseudoMetricSpace X] (φ : _root_.Flow ℝ X)

/-- Every compact subset $K \subseteq \mathrm{Fix}(\varphi)$ contained in the stationary set has
zero continuous-time topological entropy. -/
theorem topEntropyOn_subset_stationarySet {K : Set X} (hK : IsCompact K)
    (hsub : K ⊆ φ.stationarySet) :
    topEntropyOn φ K = 0 := by
  rw [topEntropyOn_def]
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) bot_le
  obtain ⟨F, hF⟩ := exists_finset_isClosedFlowSpanning_of_isCompact φ (t := 0) hK hε
  have hspan_all : ∀ t : ℝ, 0 < t → flowSpanCard φ t ε K ≤ F.card := fun t _ ↦ by
    refine flowSpanCard_le_card φ ⟨hF.1, fun y hy ↦ ?_⟩
    obtain ⟨x, hxF, hxy⟩ := hF.2 y hy
    refine ⟨x, hxF, fun s _ ↦ ?_⟩
    rw [hsub (hF.1 hxF) s, hsub hy s]
    simpa only [φ.map_zero_apply] using hxy 0 ⟨le_rfl, le_rfl⟩
  exact (topEntropyAt_eq_zero_of_forall_flowSpanCard_le φ hspan_all).le

end StationarySubsetVanishing

section EntropyCalculus

variable {X : Type*} [MetricSpace X] [CompactSpace X] (φ : _root_.Flow ℝ X)

/-- Subset monotonicity of continuous-time spanning topological entropy on compact subsets. -/
theorem topEntropyOn_mono {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hsub : K₁ ⊆ K₂) :
    topEntropyOn φ K₁ ≤ topEntropyOn φ K₂ := by
  rw [topEntropyOn_eq_toENNReal_coverEntropy φ hK₁,
    topEntropyOn_eq_toENNReal_coverEntropy φ hK₂]
  exact EReal.toENNReal_le_toENNReal (Dynamics.coverEntropy_monotone (φ 1) hsub)

/-- Finite-union maximum formula $h(\varphi, K_1 \cup K_2) = \max(h(\varphi, K_1), h(\varphi, K_2))$
for compact subsets $K_1, K_2 \subseteq X$. -/
theorem topEntropyOn_union {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    topEntropyOn φ (K₁ ∪ K₂) = max (topEntropyOn φ K₁) (topEntropyOn φ K₂) := by
  rw [topEntropyOn_eq_toENNReal_coverEntropy φ (hK₁.union hK₂),
    topEntropyOn_eq_toENNReal_coverEntropy φ hK₁,
    topEntropyOn_eq_toENNReal_coverEntropy φ hK₂,
    Dynamics.coverEntropy_union]
  rcases le_total (Dynamics.coverEntropy (φ 1) K₁) (Dynamics.coverEntropy (φ 1) K₂) with hle | hle
  · rw [max_eq_right hle, max_eq_right (EReal.toENNReal_le_toENNReal hle)]
  · rw [max_eq_left hle, max_eq_left (EReal.toENNReal_le_toENNReal hle)]

/-- The stationary set $\mathrm{Fix}(\varphi)$ has zero continuous-time topological entropy:
`topEntropyOn φ φ.stationarySet = 0`. -/
@[simp]
theorem topEntropyOn_stationarySet : topEntropyOn φ φ.stationarySet = 0 :=
  topEntropyOn_subset_stationarySet φ φ.isClosed_stationarySet.isCompact Subset.rfl

/-- Every equicontinuous $\mathbb{R}$-flow on a compact metric space has zero topological entropy.
-/
theorem topEntropy_eq_zero_of_forall_dist_le
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y ≤ δ → ∀ t : ℝ, dist (φ t x) (φ t y) ≤ ε) :
    topEntropy φ = 0 := by
  rw [topEntropy_def, topEntropyOn_def]
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) bot_le
  obtain ⟨δ, hδ, hdist⟩ := hequi ε hε
  obtain ⟨F, hF⟩ := exists_finset_isClosedFlowSpanning_of_isCompact φ (t := 0) isCompact_univ hδ
  have hspan_all : ∀ t : ℝ, 0 < t → flowSpanCard φ t ε Set.univ ≤ F.card := fun t _ ↦ by
    refine flowSpanCard_le_card φ ⟨hF.1, fun y hy ↦ ?_⟩
    obtain ⟨x, hxF, hxy⟩ := hF.2 y hy
    have hxy0 : dist x y ≤ δ := by simpa only [φ.map_zero_apply] using hxy 0 ⟨le_rfl, le_rfl⟩
    exact ⟨x, hxF, fun s _ ↦ hdist x y hxy0 s⟩
  exact (topEntropyAt_eq_zero_of_forall_flowSpanCard_le φ hspan_all).le

/-- **Bowen's Nonwandering Concentration Theorem for Continuous-Time Flows**: on any compact metric
space $X$, every continuous $\mathbb{R}$-flow $\varphi$ satisfies
$$h(\varphi) = h(\varphi, \Omega(\varphi)).$$ -/
theorem topEntropy_eq_nonWanderingSet :
    topEntropy φ = topEntropyOn φ φ.nonWanderingSet := by
  refine le_antisymm ?_
    (topEntropyOn_mono φ φ.isClosed_nonWanderingSet.isCompact isCompact_univ (subset_univ _))
  rw [topEntropy_eq_toENNReal_coverEntropy_univ φ,
    Dynamics.coverEntropy_univ_eq_nonwanderingSet (φ.continuous_toFun 1),
    topEntropyOn_eq_toENNReal_coverEntropy φ φ.isClosed_nonWanderingSet.isCompact]
  exact EReal.toENNReal_le_toENNReal
    (Dynamics.coverEntropy_monotone (φ 1) (discrete_nonwanderingSet_time_one_subset φ))

end EntropyCalculus

/-! ### Concrete witnesses -/

section Witnesses

/-- On any compact metric space $X$, the identity flow `Flow.id ℝ X` has zero continuous-time
topological entropy. -/
@[simp]
theorem topEntropy_id (X : Type*) [MetricSpace X] [CompactSpace X] :
    topEntropy (_root_.Flow.id ℝ X) = 0 := by
  refine topEntropy_eq_zero_of_forall_dist_le (_root_.Flow.id ℝ X)
    fun ε hε ↦ ⟨ε, hε, fun x y hxy t ↦ ?_⟩
  simpa only [_root_.Flow.id_apply, id_eq] using hxy

/-- The unit-period translation flow `AddCircle.translationFlow (1 : ℝ)` on `AddCircle (1 : ℝ)` has
zero continuous-time topological entropy. -/
@[simp]
theorem topEntropy_translationFlow_one :
    topEntropy (AddCircle.translationFlow (1 : ℝ)) = 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine topEntropy_eq_zero_of_forall_dist_le (AddCircle.translationFlow (1 : ℝ))
    fun ε hε ↦ ⟨ε, hε, fun x y hxy t ↦ ?_⟩
  simpa only [AddCircle.translationFlow_apply, dist_add_right] using hxy

/-- Non-vacuity witness: on `AddCircle (1 : ℝ)` at any positive scale $\varepsilon > 0$ and horizon
$t \in \mathbb{R}$, the minimal closed flow-spanning cardinality of `Set.univ` under
`AddCircle.translationFlow (1 : ℝ)` is at least `1`. -/
theorem flowSpanCard_translationFlow_one_pos {t ε : ℝ} (hε : 0 < ε) :
    1 ≤ flowSpanCard (AddCircle.translationFlow (1 : ℝ)) t ε Set.univ := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact flowSpanCard_pos_of_isCompact_nonempty (AddCircle.translationFlow (1 : ℝ))
    isCompact_univ ⟨0, trivial⟩ hε

end Witnesses

end PaperLib.Flow
