module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Feasible Path Transfer Lower Semicontinuity, Maximum Theorems, and Product Correspondences

This module develops the topological theory of feasible path transfer lower semicontinuity
(Tian–Zhou), the maximizing correspondence `MaximumTheorem.correspondenceArgmax`, the
Tian–Zhou maximum theorem, Berge's maximum theorem, Aliprantis–Border product upper hemicontinuity
(via Wallace's tube lemma on finite compact products), compactness of image unions of compact-valued
upper hemicontinuous correspondences, and separation and non-vacuity witnesses.

## Main declarations

- `MaximumTheorem.IsFeasiblePathTransferLscOn`,
  `MaximumTheorem.isFeasiblePathTransferLscOn_def`,
  `MaximumTheorem.isFeasiblePathTransferLscOn_iff`,
  `MaximumTheorem.IsFeasiblePathTransferLsc`,
  `MaximumTheorem.isFeasiblePathTransferLsc_def`,
  `MaximumTheorem.isFeasiblePathTransferLsc_iff`,
  `MaximumTheorem.isFeasiblePathTransferLscOn_univ_iff`,
  `MaximumTheorem.isFeasiblePathTransferLscOn_iff_mem_nhds`,
  `MaximumTheorem.isFeasiblePathTransferLscOn_iff_eventually`,
  `MaximumTheorem.isFeasiblePathTransferLscOn_iff_subtype`,
  `MaximumTheorem.IsFeasiblePathTransferLscOn.mono`,
  `MaximumTheorem.IsFeasiblePathTransferLsc.isFeasiblePathTransferLscOn`,
  `MaximumTheorem.IsFeasiblePathTransferLscOn.of_lowerHemicontinuousOn_of_lowerSemicontinuousOn`,
  `MaximumTheorem.IsFeasiblePathTransferLscOn.of_lowerHemicontinuousOn_of_lowerSemicontinuous`,
  `MaximumTheorem.IsFeasiblePathTransferLsc.of_lowerHemicontinuous_of_lowerSemicontinuous`:
  feasible path transfer lower semicontinuity on subsets and globally, its neighborhood and
  subtype characterizations, and sufficiency from classical lower hemicontinuity and lower
  semicontinuity.
- `MaximumTheorem.correspondenceArgmax`,
  `MaximumTheorem.correspondenceArgmax_def`,
  `MaximumTheorem.mem_correspondenceArgmax_iff`,
  `MaximumTheorem.correspondenceArgmax_subset`,
  `MaximumTheorem.correspondenceArgmax_empty`,
  `MaximumTheorem.convex_correspondenceArgmax_of_quasiconcaveOn_subset`,
  `MaximumTheorem.convex_correspondenceArgmax_of_quasiconcaveOn`,
  `MaximumTheorem.convex_correspondenceArgmax_of_quasiconcaveOn_univ`:
  the maximizing correspondence, its membership and empty-fiber API, and convexity under
  quasiconcavity.
- `MaximumTheorem.correspondenceArgmax_nonempty`,
  `MaximumTheorem.correspondenceArgmax_nonempty_of_upperSemicontinuous`,
  `MaximumTheorem.isCompact_correspondenceArgmax`,
  `MaximumTheorem.isCompact_correspondenceArgmax_of_upperSemicontinuous`,
  `MaximumTheorem.upperHemicontinuousOn_correspondenceArgmax_of_feasiblePathTransferLscOn`,
  `MaximumTheorem.upperHemicontinuousOn_correspondenceArgmax_of_upperSemicontinuous`,
  `MaximumTheorem.upperHemicontinuous_correspondenceArgmax_of_feasiblePathTransferLsc`:
  the Tian–Zhou maximum theorem (nonemptiness, compactness, and upper hemicontinuity of
  `MaximumTheorem.correspondenceArgmax`).
- `MaximumTheorem.upperHemicontinuous_correspondenceArgmax_of_continuous`,
  `MaximumTheorem.upperHemicontinuousOn_correspondenceArgmax_of_continuousOn`,
  `MaximumTheorem.upperHemicontinuousOn_correspondenceArgmax_of_continuous`,
  `MaximumTheorem.upperHemicontinuous_correspondenceArgmax_snd_of_continuous`,
  `MaximumTheorem.upperHemicontinuousOn_correspondenceArgmax_snd_of_continuousOn`,
  `MaximumTheorem.upperHemicontinuousOn_correspondenceArgmax_snd_of_continuous`:
  Berge's maximum theorem for continuous correspondences and jointly or single-variable continuous
  objectives.
- `UpperHemicontinuousOn.prod`, `UpperHemicontinuous.prod`, `UpperHemicontinuousOn.pi`,
  `UpperHemicontinuous.pi`, `UpperHemicontinuousOn.isCompact_biUnion`,
  `UpperHemicontinuous.isCompact_biUnion`:
  Aliprantis–Border product upper hemicontinuity for binary and arbitrary indexed products and
  compactness of image unions over compact domains.
- `MaximumTheorem.fptCounterexampleFun`,
  `MaximumTheorem.fptCounterexampleMap`,
  `MaximumTheorem.isFeasiblePathTransferLscOn_fptCounterexample`,
  `MaximumTheorem.not_lowerSemicontinuousWithinAt_fptCounterexampleFun_zero`,
  `MaximumTheorem.not_lowerSemicontinuousAt_fptCounterexampleFun_zero`,
  `MaximumTheorem.not_lowerHemicontinuousOn_fptCounterexampleMap`,
  `MaximumTheorem.tianZhouWitnessMap`, `MaximumTheorem.tianZhouWitnessFun`,
  `MaximumTheorem.upperHemicontinuousOn_tianZhouWitnessMap`,
  `MaximumTheorem.not_lowerHemicontinuousOn_tianZhouWitnessMap`,
  `MaximumTheorem.upperSemicontinuous_tianZhouWitnessFun`,
  `MaximumTheorem.not_lowerSemicontinuousAt_tianZhouWitnessFun_zero`,
  `MaximumTheorem.isFeasiblePathTransferLscOn_tianZhouWitness`,
  `MaximumTheorem.correspondenceArgmax_tianZhouWitness_eq`,
  `MaximumTheorem.upperHemicontinuousOn_correspondenceArgmax_tianZhouWitness`:
  separation counterexample and concrete nontrivial non-vacuity witness on `[0, 1]`.
-/

@[expose] public section

open Filter Set Topology

namespace MaximumTheorem

section FeasiblePathTransferLsc

/-- A real-valued objective $f : U \times V \to \mathbb{R}$ is *feasible path transfer lower
semicontinuous on $s \subseteq U$ with respect to $K : U \to \mathcal{P}(V)$* if for every
$u \in s$, $v \in K(u)$, and $\varepsilon > 0$, there exists an open neighborhood $O \subseteq U$
of $u$ such that for every $u' \in s \cap O$ there is $v' \in K(u')$ satisfying
$f(u, v) < f(u', v') + \varepsilon$. -/
def IsFeasiblePathTransferLscOn {U V : Type*} [TopologicalSpace U]
    (s : Set U) (K : U → Set V) (f : U × V → ℝ) : Prop :=
  ∀ u ∈ s, ∀ v ∈ K u, ∀ ε : ℝ, 0 < ε →
    ∃ O : Set U, IsOpen O ∧ u ∈ O ∧ ∀ u' ∈ s ∩ O, ∃ v' ∈ K u', f (u, v) < f (u', v') + ε

/-- Definitional unfolding of `IsFeasiblePathTransferLscOn`. -/
lemma isFeasiblePathTransferLscOn_def {U V : Type*} [TopologicalSpace U]
    (s : Set U) (K : U → Set V) (f : U × V → ℝ) :
    IsFeasiblePathTransferLscOn s K f =
      (∀ u ∈ s, ∀ v ∈ K u, ∀ ε : ℝ, 0 < ε →
        ∃ O : Set U, IsOpen O ∧ u ∈ O ∧ ∀ u' ∈ s ∩ O, ∃ v' ∈ K u', f (u, v) < f (u', v') + ε) :=
  rfl

/-- Characterization of `IsFeasiblePathTransferLscOn`. -/
@[simp, grind =]
lemma isFeasiblePathTransferLscOn_iff {U V : Type*} [TopologicalSpace U]
    {s : Set U} {K : U → Set V} {f : U × V → ℝ} :
    IsFeasiblePathTransferLscOn s K f ↔
      ∀ u ∈ s, ∀ v ∈ K u, ∀ ε : ℝ, 0 < ε →
        ∃ O : Set U, IsOpen O ∧ u ∈ O ∧ ∀ u' ∈ s ∩ O, ∃ v' ∈ K u', f (u, v) < f (u', v') + ε :=
  Iff.rfl

/-- A real-valued objective $f : U \times V \to \mathbb{R}$ is *feasible path transfer lower
semicontinuous with respect to $K : U \to \mathcal{P}(V)$* if for every $u \in U$, $v \in K(u)$,
and $\varepsilon > 0$, there exists an open neighborhood $O \subseteq U$ of $u$ such that for
every $u' \in O$ there is $v' \in K(u')$ satisfying $f(u, v) < f(u', v') + \varepsilon$. -/
def IsFeasiblePathTransferLsc {U V : Type*} [TopologicalSpace U]
    (K : U → Set V) (f : U × V → ℝ) : Prop :=
  ∀ u : U, ∀ v ∈ K u, ∀ ε : ℝ, 0 < ε →
    ∃ O : Set U, IsOpen O ∧ u ∈ O ∧ ∀ u' ∈ O, ∃ v' ∈ K u', f (u, v) < f (u', v') + ε

/-- Definitional unfolding of `IsFeasiblePathTransferLsc`. -/
lemma isFeasiblePathTransferLsc_def {U V : Type*} [TopologicalSpace U]
    (K : U → Set V) (f : U × V → ℝ) :
    IsFeasiblePathTransferLsc K f =
      (∀ u : U, ∀ v ∈ K u, ∀ ε : ℝ, 0 < ε →
        ∃ O : Set U, IsOpen O ∧ u ∈ O ∧ ∀ u' ∈ O, ∃ v' ∈ K u', f (u, v) < f (u', v') + ε) :=
  rfl

/-- Characterization of `IsFeasiblePathTransferLsc`. -/
@[simp, grind =]
lemma isFeasiblePathTransferLsc_iff {U V : Type*} [TopologicalSpace U]
    {K : U → Set V} {f : U × V → ℝ} :
    IsFeasiblePathTransferLsc K f ↔
      ∀ u : U, ∀ v ∈ K u, ∀ ε : ℝ, 0 < ε →
        ∃ O : Set U, IsOpen O ∧ u ∈ O ∧ ∀ u' ∈ O, ∃ v' ∈ K u', f (u, v) < f (u', v') + ε :=
  Iff.rfl

variable {U V : Type*} [TopologicalSpace U]

/-- Feasible path transfer lower semicontinuity on `Set.univ` coincides with global feasible path
transfer lower semicontinuity. -/
lemma isFeasiblePathTransferLscOn_univ_iff {K : U → Set V} {f : U × V → ℝ} :
    IsFeasiblePathTransferLscOn Set.univ K f ↔ IsFeasiblePathTransferLsc K f := by
  simp only [isFeasiblePathTransferLscOn_iff, isFeasiblePathTransferLsc_iff, Set.mem_univ,
    Set.univ_inter, forall_const]

/-- Neighborhood formulation of `IsFeasiblePathTransferLscOn`. -/
lemma isFeasiblePathTransferLscOn_iff_mem_nhds {s : Set U} {K : U → Set V} {f : U × V → ℝ} :
    IsFeasiblePathTransferLscOn s K f ↔
      ∀ u ∈ s, ∀ v ∈ K u, ∀ ε : ℝ, 0 < ε →
        ∃ N ∈ 𝓝 u, ∀ u' ∈ s ∩ N, ∃ v' ∈ K u', f (u, v) < f (u', v') + ε := by
  rw [isFeasiblePathTransferLscOn_iff]
  refine ⟨fun h u hu v hv ε hε ↦ ?_, fun h u hu v hv ε hε ↦ ?_⟩
  · rcases h u hu v hv ε hε with ⟨O, hOo, huO, hsub⟩
    exact ⟨O, hOo.mem_nhds huO, hsub⟩
  · rcases h u hu v hv ε hε with ⟨N, hN, hsub⟩
    rcases mem_nhds_iff.mp hN with ⟨O, hON, hOo, huO⟩
    exact ⟨O, hOo, huO, fun u' ⟨hu's, hu'O⟩ ↦ hsub u' ⟨hu's, hON hu'O⟩⟩

/-- Filter-eventually formulation of `IsFeasiblePathTransferLscOn` along `𝓝[s] u`. -/
lemma isFeasiblePathTransferLscOn_iff_eventually {s : Set U} {K : U → Set V} {f : U × V → ℝ} :
    IsFeasiblePathTransferLscOn s K f ↔
      ∀ u ∈ s, ∀ v ∈ K u, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ u' in 𝓝[s] u, ∃ v' ∈ K u', f (u, v) < f (u', v') + ε := by
  rw [isFeasiblePathTransferLscOn_iff_mem_nhds]
  refine forall₅_congr fun u _ v _ ε ↦ forall_congr' fun _ ↦ ?_
  rw [eventually_nhdsWithin_iff]
  refine ⟨fun ⟨N, hN, hsub⟩ ↦ Filter.mem_of_superset hN fun u' hu'N hu's ↦ hsub u' ⟨hu's, hu'N⟩,
    fun hev ↦ ⟨{u' : U | u' ∈ s → ∃ v' ∈ K u', f (u, v) < f (u', v') + ε}, hev,
      fun u' ⟨hu's, h⟩ ↦ h hu's⟩⟩

/-- Subtype characterization of `IsFeasiblePathTransferLscOn`: `f` is feasible path transfer lower
semicontinuous on `s` with respect to `K` if and only if its restriction to `s × V` is globally
feasible path transfer lower semicontinuous with respect to `s.domRestrict K`. -/
lemma isFeasiblePathTransferLscOn_iff_subtype {s : Set U} {K : U → Set V} {f : U × V → ℝ} :
    IsFeasiblePathTransferLscOn s K f ↔
      IsFeasiblePathTransferLsc (fun u : s ↦ K u) (fun p : s × V ↦ f (p.1, p.2)) := by
  rw [isFeasiblePathTransferLscOn_iff, isFeasiblePathTransferLsc_iff]
  refine ⟨fun h ⟨u, hu⟩ v hv ε hε ↦ ?_, fun h u hu v hv ε hε ↦ ?_⟩
  · rcases h u hu v hv ε hε with ⟨O, hOo, huO, hsub⟩
    refine ⟨Subtype.val ⁻¹' O, hOo.preimage continuous_subtype_val, huO, fun u' hu' ↦ ?_⟩
    exact hsub u'.1 ⟨u'.2, hu'⟩
  · rcases h ⟨u, hu⟩ v hv ε hε with ⟨Os, hOso, huOs, hsub⟩
    rcases isOpen_induced_iff.mp hOso with ⟨O, hOo, hOeq⟩
    refine ⟨O, hOo, ?_, fun u' ⟨hu's, hu'O⟩ ↦ ?_⟩
    · rw [← hOeq] at huOs
      exact huOs
    · have hu'Os : (⟨u', hu's⟩ : s) ∈ Os := by
        rw [← hOeq]
        exact hu'O
      exact hsub ⟨u', hu's⟩ hu'Os

/-- Monotonicity of `IsFeasiblePathTransferLscOn` under shrinking the domain subset. -/
lemma IsFeasiblePathTransferLscOn.mono {s t : Set U} {K : U → Set V} {f : U × V → ℝ}
    (h : IsFeasiblePathTransferLscOn s K f) (hts : t ⊆ s) :
    IsFeasiblePathTransferLscOn t K f := by
  intro u hu v hv ε hε
  rcases h u (hts hu) v hv ε hε with ⟨O, hOo, huO, hsub⟩
  exact ⟨O, hOo, huO, fun u' ⟨hu't, hu'O⟩ ↦ hsub u' ⟨hts hu't, hu'O⟩⟩

/-- Global feasible path transfer lower semicontinuity implies feasible path transfer lower
semicontinuity on every subset `s ⊆ U`. -/
lemma IsFeasiblePathTransferLsc.isFeasiblePathTransferLscOn {K : U → Set V} {f : U × V → ℝ}
    (h : IsFeasiblePathTransferLsc K f) (s : Set U) :
    IsFeasiblePathTransferLscOn s K f :=
  (isFeasiblePathTransferLscOn_univ_iff.mpr h).mono (Set.subset_univ s)

variable [TopologicalSpace V]

private lemma isFeasiblePathTransferLscOn_of_lhcOn_of_lscOn_graph {s : Set U} {K : U → Set V}
    {f : U × V → ℝ} (hK : LowerHemicontinuousOn K s)
    (hf : LowerSemicontinuousOn f {p : U × V | p.1 ∈ s ∧ p.2 ∈ K p.1}) :
    IsFeasiblePathTransferLscOn s K f := by
  intro u hu v hv ε hε
  have hlt : f (u, v) - ε < f (u, v) := sub_lt_self _ hε
  have hev_f := hf (u, v) ⟨hu, hv⟩ (f (u, v) - ε) hlt
  obtain ⟨N, hN, hNsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev_f
  obtain ⟨O₁, W, hO₁o, huO₁, hWo, hvW, hprod⟩ := mem_nhds_prod_iff'.mp hN
  have hev_K := lowerHemicontinuousWithinAt_iff.mp (hK u hu) W hWo ⟨v, hv, hvW⟩
  rw [eventually_nhdsWithin_iff] at hev_K
  obtain ⟨O₂, hO₂sub, hO₂o, huO₂⟩ := mem_nhds_iff.mp hev_K
  refine ⟨O₁ ∩ O₂, hO₁o.inter hO₂o, ⟨huO₁, huO₂⟩, fun u' ⟨hu's, hu'O₁, hu'O₂⟩ ↦ ?_⟩
  obtain ⟨v', hv'K, hv'W⟩ := hO₂sub hu'O₂ hu's
  have hf_lt : f (u, v) - ε < f (u', v') :=
    hNsub ⟨hprod ⟨hu'O₁, hv'W⟩, hu's, hv'K⟩
  exact ⟨v', hv'K, sub_lt_iff_lt_add.mp hf_lt⟩

/-- If $K : U \to \mathcal{P}(V)$ is lower hemicontinuous on $s \subseteq U$ and
$f : U \times V \to \mathbb{R}$ is lower semicontinuous on $s \times V$, then $f$ is feasible
path transfer lower semicontinuous on $s$ with respect to $K$. -/
theorem IsFeasiblePathTransferLscOn.of_lowerHemicontinuousOn_of_lowerSemicontinuousOn
    {s : Set U} {K : U → Set V} {f : U × V → ℝ} (hK : LowerHemicontinuousOn K s)
    (hf : LowerSemicontinuousOn f (s ×ˢ Set.univ)) :
    IsFeasiblePathTransferLscOn s K f :=
  isFeasiblePathTransferLscOn_of_lhcOn_of_lscOn_graph hK
    (hf.mono fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩)

/-- If $K : U \to \mathcal{P}(V)$ is lower hemicontinuous on $s \subseteq U$ and
$f : U \times V \to \mathbb{R}$ is globally lower semicontinuous, then $f$ is feasible path
transfer lower semicontinuous on $s$ with respect to $K$. -/
theorem IsFeasiblePathTransferLscOn.of_lowerHemicontinuousOn_of_lowerSemicontinuous
    {s : Set U} {K : U → Set V} {f : U × V → ℝ} (hK : LowerHemicontinuousOn K s)
    (hf : LowerSemicontinuous f) :
    IsFeasiblePathTransferLscOn s K f :=
  IsFeasiblePathTransferLscOn.of_lowerHemicontinuousOn_of_lowerSemicontinuousOn hK
    (hf.lowerSemicontinuousOn _)

/-- If $K : U \to \mathcal{P}(V)$ is lower hemicontinuous and $f : U \times V \to \mathbb{R}$ is
lower semicontinuous, then $f$ is feasible path transfer lower semicontinuous with respect to $K$.
-/
theorem IsFeasiblePathTransferLsc.of_lowerHemicontinuous_of_lowerSemicontinuous
    {K : U → Set V} {f : U × V → ℝ} (hK : LowerHemicontinuous K)
    (hf : LowerSemicontinuous f) :
    IsFeasiblePathTransferLsc K f :=
  isFeasiblePathTransferLscOn_univ_iff.mp
    (IsFeasiblePathTransferLscOn.of_lowerHemicontinuousOn_of_lowerSemicontinuous
      (hK.lowerHemicontinuousOn Set.univ) hf)

end FeasiblePathTransferLsc

section CorrespondenceArgmax

/-- For a constraint correspondence $K : U \to \mathcal{P}(V)$ and objective
$f : U \times V \to \mathbb{R}$, the maximizing correspondence `correspondenceArgmax K f` maps
$u \in U$ to the set $\{v \in K(u) \mid \forall w \in K(u),\ f(u, w) \le f(u, v)\}$ of maximizers
of $f(u, \cdot)$ on $K(u)$. -/
def correspondenceArgmax {U V : Type*} (K : U → Set V) (f : U × V → ℝ) (u : U) : Set V :=
  {v : V | v ∈ K u ∧ IsMaxOn (fun w ↦ f (u, w)) (K u) v}

/-- Definitional unfolding of `correspondenceArgmax`. -/
lemma correspondenceArgmax_def {U V : Type*} (K : U → Set V) (f : U × V → ℝ) (u : U) :
    correspondenceArgmax K f u = {v : V | v ∈ K u ∧ IsMaxOn (fun w ↦ f (u, w)) (K u) v} :=
  rfl

/-- A point $v \in V$ belongs to `correspondenceArgmax K f u` if and only if $v \in K(u)$ and $v$
maximizes $f(u, \cdot)$ on $K(u)$. -/
@[simp, grind =]
lemma mem_correspondenceArgmax_iff {U V : Type*} {K : U → Set V} {f : U × V → ℝ} {u : U}
    {v : V} :
    v ∈ correspondenceArgmax K f u ↔ v ∈ K u ∧ IsMaxOn (fun w ↦ f (u, w)) (K u) v :=
  Iff.rfl

/-- For every $u \in U$, `correspondenceArgmax K f u` is contained in $K(u)$. -/
lemma correspondenceArgmax_subset {U V : Type*} {K : U → Set V} {f : U × V → ℝ} {u : U} :
    correspondenceArgmax K f u ⊆ K u :=
  fun _ hv ↦ (mem_correspondenceArgmax_iff.mp hv).1

/-- Whenever $K(u) = \emptyset$, `correspondenceArgmax K f u` is empty. -/
@[simp]
lemma correspondenceArgmax_empty {U V : Type*} {K : U → Set V} {f : U × V → ℝ} {u : U}
    (hK : K u = ∅) :
    correspondenceArgmax K f u = ∅ := by
  ext v
  simp [hK]

/-- If $K(u) \subseteq T$ is convex and $f(u, \cdot)$ is quasiconcave on $T$, then
`correspondenceArgmax K f u` is convex. -/
theorem convex_correspondenceArgmax_of_quasiconcaveOn_subset {U V : Type*} [AddCommMonoid V]
    [SMul ℝ V] {K : U → Set V} {f : U × V → ℝ} {u : U} {T : Set V}
    (hK : Convex ℝ (K u)) (hKT : K u ⊆ T) (hf : QuasiconcaveOn ℝ T (fun w ↦ f (u, w))) :
    Convex ℝ (correspondenceArgmax K f u) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rw [mem_correspondenceArgmax_iff] at hv₁ hv₂ ⊢
  refine ⟨hK hv₁.1 hv₂.1 ha hb hab, isMaxOn_iff.mpr fun w hw ↦ ?_⟩
  have hmin : min (f (u, v₁)) (f (u, v₂)) ≤ f (u, a • v₁ + b • v₂) :=
    (quasiconcaveOn_iff_min_le.mp hf).2 (hKT hv₁.1) (hKT hv₂.1) ha hb hab
  exact (le_min (isMaxOn_iff.mp hv₁.2 w hw) (isMaxOn_iff.mp hv₂.2 w hw)).trans hmin

/-- If $K(u)$ is convex and $f(u, \cdot)$ is quasiconcave on $K(u)$, then
`correspondenceArgmax K f u` is convex. -/
theorem convex_correspondenceArgmax_of_quasiconcaveOn {U V : Type*} [AddCommMonoid V] [SMul ℝ V]
    {K : U → Set V} {f : U × V → ℝ} {u : U}
    (hK : Convex ℝ (K u)) (hf : QuasiconcaveOn ℝ (K u) (fun w ↦ f (u, w))) :
    Convex ℝ (correspondenceArgmax K f u) :=
  convex_correspondenceArgmax_of_quasiconcaveOn_subset hK Subset.rfl hf

/-- If $K(u)$ is convex and $f(u, \cdot)$ is quasiconcave on `Set.univ`, then
`correspondenceArgmax K f u` is convex. -/
theorem convex_correspondenceArgmax_of_quasiconcaveOn_univ {U V : Type*} [AddCommMonoid V]
    [SMul ℝ V] {K : U → Set V} {f : U × V → ℝ} {u : U}
    (hK : Convex ℝ (K u)) (hf : QuasiconcaveOn ℝ Set.univ (fun w ↦ f (u, w))) :
    Convex ℝ (correspondenceArgmax K f u) :=
  convex_correspondenceArgmax_of_quasiconcaveOn_subset hK (Set.subset_univ _) hf

end CorrespondenceArgmax

section TianZhouMaximum

/-- If $K(u)$ is nonempty and compact and $f(u, \cdot)$ is upper semicontinuous on $K(u)$, then
`correspondenceArgmax K f u` is nonempty. -/
theorem correspondenceArgmax_nonempty {U V : Type*} [TopologicalSpace V] {K : U → Set V}
    {f : U × V → ℝ} {u : U} (hK_ne : (K u).Nonempty) (hK_cpt : IsCompact (K u))
    (hf : UpperSemicontinuousOn (fun w ↦ f (u, w)) (K u)) :
    (correspondenceArgmax K f u).Nonempty := by
  obtain ⟨v, hvK, hvmax⟩ := hf.exists_isMaxOn hK_ne hK_cpt
  exact ⟨v, mem_correspondenceArgmax_iff.mpr ⟨hvK, hvmax⟩⟩

/-- If $K(u)$ is nonempty and compact and $f : U \times V \to \mathbb{R}$ is upper
semicontinuous, then `correspondenceArgmax K f u` is nonempty. -/
theorem correspondenceArgmax_nonempty_of_upperSemicontinuous {U V : Type*} [TopologicalSpace U]
    [TopologicalSpace V] {K : U → Set V} {f : U × V → ℝ} {u : U} (hK_ne : (K u).Nonempty)
    (hK_cpt : IsCompact (K u)) (hf : UpperSemicontinuous f) :
    (correspondenceArgmax K f u).Nonempty :=
  correspondenceArgmax_nonempty hK_ne hK_cpt
    ((hf.comp (continuous_const.prodMk continuous_id)).upperSemicontinuousOn (K u))

/-- If $K(u)$ is compact and $f(u, \cdot)$ is upper semicontinuous on $K(u)$, then
`correspondenceArgmax K f u` is compact (without requiring $V$ to be Hausdorff). -/
theorem isCompact_correspondenceArgmax {U V : Type*} [TopologicalSpace V] {K : U → Set V}
    {f : U × V → ℝ} {u : U} (hK_cpt : IsCompact (K u))
    (hf : UpperSemicontinuousOn (fun w ↦ f (u, w)) (K u)) :
    IsCompact (correspondenceArgmax K f u) := by
  rcases (K u).eq_empty_or_nonempty with hK_empty | hK_ne
  · rw [correspondenceArgmax_empty hK_empty]
    exact isCompact_empty
  · obtain ⟨v₀, hv₀⟩ := correspondenceArgmax_nonempty hK_ne hK_cpt hf
    have h_eq : correspondenceArgmax K f u =
        K u ∩ (fun w ↦ f (u, w)) ⁻¹' Set.Ici (f (u, v₀)) := by
      ext w
      rw [mem_correspondenceArgmax_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
      refine ⟨fun ⟨hwK, hwmax⟩ ↦
          ⟨hwK, isMaxOn_iff.mp hwmax v₀ (mem_correspondenceArgmax_iff.mp hv₀).1⟩,
        fun ⟨hwK, hle⟩ ↦ ⟨hwK, isMaxOn_iff.mpr fun z hz ↦ ?_⟩⟩
      exact (isMaxOn_iff.mp (mem_correspondenceArgmax_iff.mp hv₀).2 z hz).trans hle
    rw [h_eq]
    exact hf.isCompact_inter_preimage_Ici hK_cpt (f (u, v₀))

/-- If $K(u)$ is compact and $f : U \times V \to \mathbb{R}$ is upper semicontinuous, then
`correspondenceArgmax K f u` is compact. -/
theorem isCompact_correspondenceArgmax_of_upperSemicontinuous {U V : Type*} [TopologicalSpace U]
    [TopologicalSpace V] {K : U → Set V} {f : U × V → ℝ} {u : U} (hK_cpt : IsCompact (K u))
    (hf : UpperSemicontinuous f) :
    IsCompact (correspondenceArgmax K f u) :=
  isCompact_correspondenceArgmax hK_cpt
    ((hf.comp (continuous_const.prodMk continuous_id)).upperSemicontinuousOn (K u))

private lemma upperHemicontinuousOn_correspondenceArgmax_of_fptLscOn_graph {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] {s : Set U} {K : U → Set V} {f : U × V → ℝ}
    (hK_uhc : UpperHemicontinuousOn K s) (hK_ne : ∀ u ∈ s, (K u).Nonempty)
    (hK_cpt : ∀ u ∈ s, IsCompact (K u))
    (hf_usc : UpperSemicontinuousOn f {p : U × V | p.1 ∈ s ∧ p.2 ∈ K p.1})
    (hf_fpt : IsFeasiblePathTransferLscOn s K f) :
    UpperHemicontinuousOn (correspondenceArgmax K f) s := by
  classical
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  intro u₀ hu₀s W hWo hMW
  have hf_slice : UpperSemicontinuousOn (fun w ↦ f (u₀, w)) (K u₀) :=
    hf_usc.comp (continuous_const.prodMk continuous_id).continuousOn
      fun w hw ↦ ⟨hu₀s, hw⟩
  obtain ⟨v₀, hv₀⟩ := correspondenceArgmax_nonempty (hK_ne u₀ hu₀s) (hK_cpt u₀ hu₀s) hf_slice
  have hv₀K : v₀ ∈ K u₀ := correspondenceArgmax_subset hv₀
  have h_local : ∀ w : V, ∃ (Uw Ow : Set U) (Gw : Set V),
      IsOpen Uw ∧ u₀ ∈ Uw ∧ IsOpen Ow ∧ u₀ ∈ Ow ∧ IsOpen Gw ∧
      (w ∈ K u₀ ∩ Wᶜ → w ∈ Gw ∧
        (∀ u ∈ s ∩ Uw, ∀ w' ∈ K u ∩ Gw, f (u, w') < (f (u₀, v₀) + f (u₀, w)) / 2) ∧
        (∀ u ∈ s ∩ Ow, ∃ v' ∈ K u, (f (u₀, v₀) + f (u₀, w)) / 2 < f (u, v'))) := fun w ↦ by
    by_cases hw : w ∈ K u₀ ∩ Wᶜ
    · have hw_not_max : w ∉ correspondenceArgmax K f u₀ := fun hmax ↦ hw.2 (hMW hmax)
      have hw_lt : f (u₀, w) < f (u₀, v₀) := by
        by_contra! hle
        apply hw_not_max
        refine mem_correspondenceArgmax_iff.mpr ⟨hw.1, isMaxOn_iff.mpr fun z hz ↦ ?_⟩
        exact (isMaxOn_iff.mp (mem_correspondenceArgmax_iff.mp hv₀).2 z hz).trans hle
      let mid : ℝ := (f (u₀, v₀) + f (u₀, w)) / 2
      have hw_lt_mid : f (u₀, w) < mid := by
        dsimp only [mid]
        linarith
      have hε_pos : 0 < (f (u₀, v₀) - f (u₀, w)) / 2 := by linarith
      have hev_usc := hf_usc (u₀, w) ⟨hu₀s, hw.1⟩ mid hw_lt_mid
      obtain ⟨N, hN, hNsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev_usc
      obtain ⟨Uw, Gw, hUwo, hu₀Uw, hGwo, hwGw, hprod⟩ := mem_nhds_prod_iff'.mp hN
      obtain ⟨Ow, hOwo, hu₀Ow, hOwsub⟩ :=
        hf_fpt u₀ hu₀s v₀ hv₀K ((f (u₀, v₀) - f (u₀, w)) / 2) hε_pos
      refine ⟨Uw, Ow, Gw, hUwo, hu₀Uw, hOwo, hu₀Ow, hGwo, fun _ ↦ ⟨hwGw, ?_, ?_⟩⟩
      · intro u ⟨hus, huUw⟩ w' ⟨hw'K, hw'Gw⟩
        exact hNsub ⟨hprod ⟨huUw, hw'Gw⟩, hus, hw'K⟩
      · intro u huO
        obtain ⟨v', hv'K, hv'lt⟩ := hOwsub u huO
        refine ⟨v', hv'K, ?_⟩
        linarith
    · exact ⟨Set.univ, Set.univ, Set.univ, isOpen_univ, Set.mem_univ _, isOpen_univ,
        Set.mem_univ _, isOpen_univ, fun h ↦ (hw h).elim⟩
  choose Uw Ow Gw hUwo hu₀Uw hOwo hu₀Ow hGwo hspec using h_local
  have hC_cpt : IsCompact (K u₀ ∩ Wᶜ) := (hK_cpt u₀ hu₀s).inter_right hWo.isClosed_compl
  obtain ⟨b, hb_sub, hb_fin, hb_cover⟩ := hC_cpt.elim_finite_subcover_image
    (fun w _ ↦ hGwo w) (fun w hw ↦ mem_biUnion hw (hspec w hw).1)
  have hK_cov : K u₀ ⊆ W ∪ ⋃ w ∈ b, Gw w := fun w hwK ↦ by
    by_cases hwW : w ∈ W
    · exact Or.inl hwW
    · exact Or.inr (hb_cover ⟨hwK, hwW⟩)
  have hUnion_open : IsOpen (W ∪ ⋃ w ∈ b, Gw w) :=
    hWo.union (_root_.isOpen_biUnion fun w _ ↦ hGwo w)
  have hev_K := hK_uhc.forall_isOpen u₀ hu₀s (W ∪ ⋃ w ∈ b, Gw w) hUnion_open hK_cov
  have hU_mem : (⋂ w ∈ b, Uw w) ∈ 𝓝[s] u₀ :=
    nhdsWithin_le_nhds ((biInter_mem hb_fin).mpr fun w _ ↦ (hUwo w).mem_nhds (hu₀Uw w))
  have hO_mem : (⋂ w ∈ b, Ow w) ∈ 𝓝[s] u₀ :=
    nhdsWithin_le_nhds ((biInter_mem hb_fin).mpr fun w _ ↦ (hOwo w).mem_nhds (hu₀Ow w))
  filter_upwards [hev_K, hU_mem, hO_mem, self_mem_nhdsWithin] with u huK huU huO hus
  intro w' hw'max
  have hw'K : w' ∈ K u := correspondenceArgmax_subset hw'max
  by_contra hw'W
  rcases huK hw'K with hw'inW | hw'Union
  · exact hw'W hw'inW
  · obtain ⟨w, hwb, hw'Gw⟩ := Set.mem_iUnion₂.mp hw'Union
    have hspec_w := (hspec w (hb_sub hwb)).2
    have hlt_w' : f (u, w') < (f (u₀, v₀) + f (u₀, w)) / 2 :=
      hspec_w.1 u ⟨hus, Set.mem_iInter₂.mp huU w hwb⟩ w' ⟨hw'K, hw'Gw⟩
    obtain ⟨v', hv'K, hgt_v'⟩ := hspec_w.2 u ⟨hus, Set.mem_iInter₂.mp huO w hwb⟩
    have hle_max : f (u, v') ≤ f (u, w') :=
      isMaxOn_iff.mp (mem_correspondenceArgmax_iff.mp hw'max).2 v' hv'K
    linarith

/-- **Tian–Zhou Maximum Theorem (subset domain)**: let $U, V$ be topological spaces,
$s \subseteq U$, and $K : U \to \mathcal{P}(V)$ be upper hemicontinuous on $s$ with nonempty compact
values on $s$.
If $f : U \times V \to \mathbb{R}$ is upper semicontinuous on $s \times V$ and feasible path
transfer lower semicontinuous on $s$ with respect to $K$, then `correspondenceArgmax K f` is upper
hemicontinuous on $s$. -/
theorem upperHemicontinuousOn_correspondenceArgmax_of_feasiblePathTransferLscOn
    {U V : Type*} [TopologicalSpace U] [TopologicalSpace V] {s : Set U} {K : U → Set V}
    {f : U × V → ℝ} (hK_uhc : UpperHemicontinuousOn K s) (hK_ne : ∀ u ∈ s, (K u).Nonempty)
    (hK_cpt : ∀ u ∈ s, IsCompact (K u)) (hf_usc : UpperSemicontinuousOn f (s ×ˢ Set.univ))
    (hf_fpt : IsFeasiblePathTransferLscOn s K f) :
    UpperHemicontinuousOn (correspondenceArgmax K f) s :=
  upperHemicontinuousOn_correspondenceArgmax_of_fptLscOn_graph hK_uhc hK_ne hK_cpt
    (hf_usc.mono fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩) hf_fpt

/-- **Tian–Zhou Maximum Theorem (subset domain, globally upper semicontinuous objective)**: if
$K : U \to \mathcal{P}(V)$ is upper hemicontinuous on $s \subseteq U$ with nonempty compact values
on $s$, and $f : U \times V \to \mathbb{R}$ is globally upper semicontinuous and feasible path
transfer lower semicontinuous on $s$ with respect to $K$, then `correspondenceArgmax K f` is upper
hemicontinuous on $s$. -/
theorem upperHemicontinuousOn_correspondenceArgmax_of_upperSemicontinuous
    {U V : Type*} [TopologicalSpace U] [TopologicalSpace V] {s : Set U} {K : U → Set V}
    {f : U × V → ℝ} (hK_uhc : UpperHemicontinuousOn K s) (hK_ne : ∀ u ∈ s, (K u).Nonempty)
    (hK_cpt : ∀ u ∈ s, IsCompact (K u)) (hf_usc : UpperSemicontinuous f)
    (hf_fpt : IsFeasiblePathTransferLscOn s K f) :
    UpperHemicontinuousOn (correspondenceArgmax K f) s :=
  upperHemicontinuousOn_correspondenceArgmax_of_feasiblePathTransferLscOn hK_uhc hK_ne hK_cpt
    (hf_usc.upperSemicontinuousOn _) hf_fpt

/-- **Tian–Zhou Maximum Theorem (global)**: let $U, V$ be topological spaces and let
$K : U \to \mathcal{P}(V)$ be upper hemicontinuous with nonempty compact values. If
$f : U \times V \to \mathbb{R}$ is upper semicontinuous and feasible path transfer lower
semicontinuous with respect to $K$, then `correspondenceArgmax K f` is upper hemicontinuous. -/
theorem upperHemicontinuous_correspondenceArgmax_of_feasiblePathTransferLsc
    {U V : Type*} [TopologicalSpace U] [TopologicalSpace V] {K : U → Set V} {f : U × V → ℝ}
    (hK_uhc : UpperHemicontinuous K) (hK_ne : ∀ u, (K u).Nonempty)
    (hK_cpt : ∀ u, IsCompact (K u)) (hf_usc : UpperSemicontinuous f)
    (hf_fpt : IsFeasiblePathTransferLsc K f) :
    UpperHemicontinuous (correspondenceArgmax K f) :=
  upperHemicontinuousOn_univ_iff.mp
    (upperHemicontinuousOn_correspondenceArgmax_of_upperSemicontinuous
      (hK_uhc.upperHemicontinuousOn Set.univ) (fun u _ ↦ hK_ne u) (fun u _ ↦ hK_cpt u)
      hf_usc (hf_fpt.isFeasiblePathTransferLscOn Set.univ))

end TianZhouMaximum

section BergeMaximumCorollaries

/-- **Berge's Maximum Theorem (global, joint continuous objective)**: if
$K : U \to \mathcal{P}(V)$ is upper and lower hemicontinuous with nonempty compact values and
$f : U \times V \to \mathbb{R}$ is continuous, then `correspondenceArgmax K f` is upper
hemicontinuous. -/
theorem upperHemicontinuous_correspondenceArgmax_of_continuous {U V : Type*} [TopologicalSpace U]
    [TopologicalSpace V] {K : U → Set V} {f : U × V → ℝ} (hK_uhc : UpperHemicontinuous K)
    (hK_lhc : LowerHemicontinuous K) (hK_ne : ∀ u, (K u).Nonempty)
    (hK_cpt : ∀ u, IsCompact (K u)) (hf : Continuous f) :
    UpperHemicontinuous (correspondenceArgmax K f) :=
  upperHemicontinuous_correspondenceArgmax_of_feasiblePathTransferLsc hK_uhc hK_ne hK_cpt
    hf.upperSemicontinuous
    (IsFeasiblePathTransferLsc.of_lowerHemicontinuous_of_lowerSemicontinuous
      hK_lhc hf.lowerSemicontinuous)

/-- **Berge's Maximum Theorem (subset domain, continuous on $s \times V$)**: if
$K : U \to \mathcal{P}(V)$ is upper and lower hemicontinuous on $s \subseteq U$ with nonempty
compact values on $s$ and $f : U \times V \to \mathbb{R}$ is continuous on $s \times V$, then
`correspondenceArgmax K f` is upper hemicontinuous on $s$. -/
theorem upperHemicontinuousOn_correspondenceArgmax_of_continuousOn {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] {s : Set U} {K : U → Set V} {f : U × V → ℝ}
    (hK_uhc : UpperHemicontinuousOn K s) (hK_lhc : LowerHemicontinuousOn K s)
    (hK_ne : ∀ u ∈ s, (K u).Nonempty) (hK_cpt : ∀ u ∈ s, IsCompact (K u))
    (hf : ContinuousOn f (s ×ˢ Set.univ)) :
    UpperHemicontinuousOn (correspondenceArgmax K f) s :=
  upperHemicontinuousOn_correspondenceArgmax_of_feasiblePathTransferLscOn hK_uhc hK_ne hK_cpt
    hf.upperSemicontinuousOn
    (IsFeasiblePathTransferLscOn.of_lowerHemicontinuousOn_of_lowerSemicontinuousOn
      hK_lhc hf.lowerSemicontinuousOn)

/-- **Berge's Maximum Theorem (subset domain, globally continuous objective)**: if
$K : U \to \mathcal{P}(V)$ is upper and lower hemicontinuous on $s \subseteq U$ with nonempty
compact values on $s$ and $f : U \times V \to \mathbb{R}$ is continuous, then
`correspondenceArgmax K f` is upper hemicontinuous on $s$. -/
theorem upperHemicontinuousOn_correspondenceArgmax_of_continuous {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] {s : Set U} {K : U → Set V} {f : U × V → ℝ}
    (hK_uhc : UpperHemicontinuousOn K s) (hK_lhc : LowerHemicontinuousOn K s)
    (hK_ne : ∀ u ∈ s, (K u).Nonempty) (hK_cpt : ∀ u ∈ s, IsCompact (K u))
    (hf : Continuous f) :
    UpperHemicontinuousOn (correspondenceArgmax K f) s :=
  upperHemicontinuousOn_correspondenceArgmax_of_continuousOn hK_uhc hK_lhc hK_ne hK_cpt
    hf.continuousOn

/-- **Berge's Maximum Theorem (global, $V$-only continuous objective)**: if
$K : U \to \mathcal{P}(V)$ is upper and lower hemicontinuous with nonempty compact values and
$f : V \to \mathbb{R}$ is continuous, then `correspondenceArgmax K (fun p ↦ f p.2)` is upper
hemicontinuous. -/
theorem upperHemicontinuous_correspondenceArgmax_snd_of_continuous {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] {K : U → Set V} {f : V → ℝ}
    (hK_uhc : UpperHemicontinuous K) (hK_lhc : LowerHemicontinuous K)
    (hK_ne : ∀ u, (K u).Nonempty) (hK_cpt : ∀ u, IsCompact (K u)) (hf : Continuous f) :
    UpperHemicontinuous (correspondenceArgmax K (fun p ↦ f p.2)) :=
  upperHemicontinuous_correspondenceArgmax_of_continuous hK_uhc hK_lhc hK_ne hK_cpt
    (hf.comp continuous_snd)

/-- **Berge's Maximum Theorem (subset domain, $V$-only objective continuous on $T$)**: if
$K : U \to \mathcal{P}(V)$ is upper and lower hemicontinuous on $s \subseteq U$ with nonempty
compact values satisfying $K(u) \subseteq T$ for all $u \in s$, and $f : V \to \mathbb{R}$ is
continuous on $T$, then `correspondenceArgmax K (fun p ↦ f p.2)` is upper hemicontinuous on
$s$. -/
theorem upperHemicontinuousOn_correspondenceArgmax_snd_of_continuousOn {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] {s : Set U} {T : Set V} {K : U → Set V}
    {f : V → ℝ} (hK_uhc : UpperHemicontinuousOn K s) (hK_lhc : LowerHemicontinuousOn K s)
    (hK_ne : ∀ u ∈ s, (K u).Nonempty) (hK_cpt : ∀ u ∈ s, IsCompact (K u))
    (hKT : ∀ u ∈ s, K u ⊆ T) (hf : ContinuousOn f T) :
    UpperHemicontinuousOn (correspondenceArgmax K (fun p ↦ f p.2)) s := by
  have hf_prod : ContinuousOn (fun p : U × V ↦ f p.2) (s ×ˢ T) :=
    hf.comp continuousOn_snd fun _ hp ↦ hp.2
  have hf_graph_sub : {p : U × V | p.1 ∈ s ∧ p.2 ∈ K p.1} ⊆ s ×ˢ T :=
    fun p hp ↦ ⟨hp.1, hKT p.1 hp.1 hp.2⟩
  exact upperHemicontinuousOn_correspondenceArgmax_of_fptLscOn_graph hK_uhc hK_ne hK_cpt
    (hf_prod.upperSemicontinuousOn.mono hf_graph_sub)
    (isFeasiblePathTransferLscOn_of_lhcOn_of_lscOn_graph hK_lhc
      (hf_prod.lowerSemicontinuousOn.mono hf_graph_sub))

/-- **Berge's Maximum Theorem (subset domain, $V$-only globally continuous objective)**: if
$K : U \to \mathcal{P}(V)$ is upper and lower hemicontinuous on $s \subseteq U$ with nonempty
compact values on $s$ and $f : V \to \mathbb{R}$ is continuous, then
`correspondenceArgmax K (fun p ↦ f p.2)` is upper hemicontinuous on $s$. -/
theorem upperHemicontinuousOn_correspondenceArgmax_snd_of_continuous {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] {s : Set U} {K : U → Set V} {f : V → ℝ}
    (hK_uhc : UpperHemicontinuousOn K s) (hK_lhc : LowerHemicontinuousOn K s)
    (hK_ne : ∀ u ∈ s, (K u).Nonempty) (hK_cpt : ∀ u ∈ s, IsCompact (K u))
    (hf : Continuous f) :
    UpperHemicontinuousOn (correspondenceArgmax K (fun p ↦ f p.2)) s :=
  upperHemicontinuousOn_correspondenceArgmax_snd_of_continuousOn hK_uhc hK_lhc hK_ne hK_cpt
    (fun _ _ ↦ Set.subset_univ _) hf.continuousOn

end BergeMaximumCorollaries

end MaximumTheorem

section ProductUhcAndCompactUnion

private lemma exists_pi_open_subset_of_isCompact_card (n : ℕ) {κ : Type*} [Fintype κ]
    {Y : κ → Type*} [∀ i, TopologicalSpace (Y i)] {K : ∀ i, Set (Y i)}
    (hcard : Fintype.card κ = n) (hK : ∀ i, IsCompact (K i)) {W : Set (∀ i, Y i)}
    (hWo : IsOpen W) (hKW : Set.univ.pi K ⊆ W) :
    ∃ U : ∀ i, Set (Y i), (∀ i, IsOpen (U i) ∧ K i ⊆ U i) ∧ Set.univ.pi U ⊆ W := by
  classical
  induction n generalizing κ with
  | zero =>
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨fun _ ↦ Set.univ, fun i ↦ isEmptyElim i, ?_⟩
    intro z _
    apply hKW
    intro i _
    exact isEmptyElim i
  | succ m ih =>
    have hpos : 0 < Fintype.card κ := by omega
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
    let κ' := {i : κ // i ≠ i₀}
    let toFun : (∀ i : κ, Y i) → Y i₀ × (∀ i : κ', Y i) :=
      fun z ↦ (z i₀, fun i ↦ z i.1)
    let invFun : Y i₀ × (∀ i : κ', Y i) → (∀ i : κ, Y i) :=
      fun p i ↦ if hi : i = i₀ then hi ▸ p.1 else p.2 ⟨i, hi⟩
    have h_left_inv : Function.LeftInverse invFun toFun := by
      intro z
      ext i
      dsimp only [invFun, toFun]
      split_ifs with hi
      · subst hi; rfl
      · rfl
    have h_right_inv : Function.RightInverse invFun toFun := by
      rintro ⟨y₀, z'⟩
      ext x
      · simp [invFun, toFun]
      · dsimp only [invFun, toFun]
        rw [dite_eq_right x.2]
    have h_cont_to : Continuous toFun :=
      (continuous_apply i₀).prodMk (continuous_pi fun i ↦ continuous_apply i.1)
    have h_cont_inv : Continuous invFun := by
      refine continuous_pi fun i ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        convert continuous_fst using 1
        ext p
        simp [invFun]
      · convert (continuous_apply (⟨i, hi⟩ : κ')).comp continuous_snd using 1
        ext p
        dsimp only [invFun, Function.comp_apply]
        rw [dite_eq_right hi]
    let e : (∀ i : κ, Y i) ≃ₜ Y i₀ × (∀ i : κ', Y i) :=
      ⟨⟨toFun, invFun, h_left_inv, h_right_inv⟩, h_cont_to, h_cont_inv⟩
    let K' : ∀ i : κ', Set (Y i) := fun i ↦ K i.1
    have hK'_cpt : IsCompact (Set.univ.pi K') := isCompact_univ_pi fun i ↦ hK i.1
    have hW'_open : IsOpen (e.symm ⁻¹' W) := hWo.preimage e.symm.continuous
    have h_prod_sub : K i₀ ×ˢ Set.univ.pi K' ⊆ e.symm ⁻¹' W := by
      rintro ⟨y₀, z'⟩ ⟨hy₀, hz'⟩
      apply hKW
      intro i _
      change invFun (y₀, z') i ∈ K i
      dsimp only [invFun]
      split_ifs with hi
      · subst hi; exact hy₀
      · exact hz' ⟨i, hi⟩ (Set.mem_univ _)
    obtain ⟨U₀, V', hU₀o, hV'o, hK₀U₀, hK'V', hprodUV⟩ :=
      generalized_tube_lemma (hK i₀) hK'_cpt hW'_open h_prod_sub
    have hcard' : Fintype.card κ' = m := by
      have hsub := Fintype.card_subtype_compl (fun i : κ ↦ i = i₀)
      simp only [Fintype.card_subtype_eq] at hsub
      have hcongr : Fintype.card κ' = Fintype.card {i : κ // ¬ i = i₀} :=
        Fintype.card_congr (Equiv.refl _)
      omega
    obtain ⟨U', hU'spec, hU'sub⟩ := ih hcard' (fun i ↦ hK i.1) hV'o hK'V'
    refine ⟨fun i ↦ if hi : i = i₀ then hi ▸ U₀ else U' ⟨i, hi⟩, fun i ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hi
      · subst hi; exact ⟨hU₀o, hK₀U₀⟩
      · exact hU'spec ⟨i, hi⟩
    · intro z hz
      have h_mem_prod : e z ∈ U₀ ×ˢ V' := by
        refine ⟨?_, hU'sub ?_⟩
        · have hz₀ := hz i₀ (Set.mem_univ _)
          dsimp only at hz₀
          rw [dite_eq_left rfl] at hz₀
          exact hz₀
        · intro i _
          have hzi := hz i.1 (Set.mem_univ _)
          dsimp only at hzi
          rw [dite_eq_right i.2] at hzi
          exact hzi
      have hmem : e.symm (e z) ∈ W := hprodUV h_mem_prod
      rwa [e.symm_apply_apply] at hmem

private lemma exists_pi_open_subset_of_isCompact_finite {κ : Type*} [Finite κ]
    {Y : κ → Type*} [∀ i, TopologicalSpace (Y i)] {K : ∀ i, Set (Y i)}
    (hK : ∀ i, IsCompact (K i)) {W : Set (∀ i, Y i)} (hWo : IsOpen W)
    (hKW : Set.univ.pi K ⊆ W) :
    ∃ U : ∀ i, Set (Y i), (∀ i, IsOpen (U i) ∧ K i ⊆ U i) ∧ Set.univ.pi U ⊆ W := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  exact exists_pi_open_subset_of_isCompact_card (Fintype.card κ) rfl hK hWo hKW

/-- **Aliprantis–Border Product Upper Hemicontinuity (binary, subset domain)**: if
$\Phi_1 : E \to \mathcal{P}(Y_1)$ and $\Phi_2 : E \to \mathcal{P}(Y_2)$ are upper
hemicontinuous on $s \subseteq E$ with compact values on $s$, then $x \mapsto \Phi_1(x) \times
\Phi_2(x)$ is upper hemicontinuous on $s$. -/
theorem UpperHemicontinuousOn.prod {E Y₁ Y₂ : Type*} [TopologicalSpace E] [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] {s : Set E} {Φ₁ : E → Set Y₁} {Φ₂ : E → Set Y₂}
    (hΦ₁ : UpperHemicontinuousOn Φ₁ s) (hΦ₂ : UpperHemicontinuousOn Φ₂ s)
    (hΦ₁_cpt : ∀ x ∈ s, IsCompact (Φ₁ x)) (hΦ₂_cpt : ∀ x ∈ s, IsCompact (Φ₂ x)) :
    UpperHemicontinuousOn (fun x ↦ Φ₁ x ×ˢ Φ₂ x) s := by
  rw [upperHemicontinuousOn_iff_forall_isOpen] at hΦ₁ hΦ₂ ⊢
  intro x hx W hWo hsub
  obtain ⟨U₁, U₂, hU₁o, hU₂o, hsub₁, hsub₂, hprod⟩ :=
    generalized_tube_lemma (hΦ₁_cpt x hx) (hΦ₂_cpt x hx) hWo hsub
  filter_upwards [hΦ₁ x hx U₁ hU₁o hsub₁, hΦ₂ x hx U₂ hU₂o hsub₂] with x' hx'₁ hx'₂
  exact (Set.prod_mono hx'₁ hx'₂).trans hprod

/-- **Aliprantis–Border Product Upper Hemicontinuity (binary, global)**: if
$\Phi_1 : E \to \mathcal{P}(Y_1)$ and $\Phi_2 : E \to \mathcal{P}(Y_2)$ are upper
hemicontinuous with compact values, then $x \mapsto \Phi_1(x) \times \Phi_2(x)$ is upper
hemicontinuous. -/
theorem UpperHemicontinuous.prod {E Y₁ Y₂ : Type*} [TopologicalSpace E] [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] {Φ₁ : E → Set Y₁} {Φ₂ : E → Set Y₂}
    (hΦ₁ : UpperHemicontinuous Φ₁) (hΦ₂ : UpperHemicontinuous Φ₂)
    (hΦ₁_cpt : ∀ x, IsCompact (Φ₁ x)) (hΦ₂_cpt : ∀ x, IsCompact (Φ₂ x)) :
    UpperHemicontinuous (fun x ↦ Φ₁ x ×ˢ Φ₂ x) :=
  upperHemicontinuousOn_univ_iff.mp
    ((hΦ₁.upperHemicontinuousOn Set.univ).prod (hΦ₂.upperHemicontinuousOn Set.univ)
      (fun x _ ↦ hΦ₁_cpt x) (fun x _ ↦ hΦ₂_cpt x))

/-- **Aliprantis–Border Product Upper Hemicontinuity (arbitrary indexed product, subset domain)**:
for an arbitrary index type $\iota$, if each coordinate correspondence
$\Phi_i : E \to \mathcal{P}(Y_i)$ is upper hemicontinuous on $s \subseteq E$ with compact values
on $s$, then the product correspondence $x \mapsto \prod_{i \in \iota} \Phi_i(x)$ is upper
hemicontinuous on $s$. -/
theorem UpperHemicontinuousOn.pi {ι E : Type*} {Y : ι → Type*} [TopologicalSpace E]
    [∀ i, TopologicalSpace (Y i)] {s : Set E} {Φ : ∀ i, E → Set (Y i)}
    (hΦ : ∀ i, UpperHemicontinuousOn (Φ i) s)
    (hΦ_cpt : ∀ i, ∀ x ∈ s, IsCompact (Φ i x)) :
    UpperHemicontinuousOn (fun x ↦ Set.pi Set.univ fun i ↦ Φ i x) s := by
  classical
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  intro x hx W hWo hsub
  by_cases hne : ∀ i : ι, (Φ i x).Nonempty
  · let K : Set (∀ i, Y i) := Set.pi Set.univ fun i ↦ Φ i x
    have hK_cpt : IsCompact K := isCompact_univ_pi fun i ↦ hΦ_cpt i x hx
    have hcover_loc : ∀ y ∈ K, ∃ (I : Finset ι) (u : ∀ i, Set (Y i)),
        (∀ i ∈ I, IsOpen (u i) ∧ y i ∈ u i) ∧ (I : Set ι).pi u ⊆ W :=
      fun y hyK ↦ isOpen_pi_iff.mp hWo y (hsub hyK)
    choose I u hu_open hu_sub using fun y : K ↦ hcover_loc y.1 y.2
    let B : K → Set (∀ i, Y i) := fun y ↦ (I y : Set ι).pi (u y)
    have hB_open : ∀ y : K, IsOpen (B y) :=
      fun y ↦ isOpen_set_pi (I y).finite_toSet (fun i hi ↦ (hu_open y i hi).1)
    have hB_cov : K ⊆ ⋃ y : K, B y := fun y hyK ↦
      Set.mem_iUnion.mpr ⟨⟨y, hyK⟩, fun i hi ↦ (hu_open ⟨y, hyK⟩ i hi).2⟩
    obtain ⟨F, hF_cov⟩ := hK_cpt.elim_finite_subcover B hB_open hB_cov
    let J : Finset ι := F.biUnion I
    let W_J : Set (∀ i : J, Y i) :=
      ⋃ y ∈ F, Set.univ.pi (fun i : J ↦ if hi : i.1 ∈ I y then u y i.1 else Set.univ)
    have hWJ_open : IsOpen W_J := by
      refine isOpen_biUnion fun y _ ↦ isOpen_set_pi Set.finite_univ fun i _ ↦ ?_
      split_ifs with hi
      · exact (hu_open y i.1 hi).1
      · exact isOpen_univ
    have hKJ_sub : Set.univ.pi (fun i : J ↦ Φ i.1 x) ⊆ W_J := by
      intro z_J hz_J
      let z : ∀ i, Y i := fun i ↦ if hi : i ∈ J then z_J ⟨i, hi⟩ else (hne i).some
      have hzK : z ∈ K := by
        intro i _
        dsimp only [z]
        split_ifs with hi
        · exact hz_J ⟨i, hi⟩ (Set.mem_univ _)
        · exact (hne i).some_mem
      obtain ⟨y, hyF, hzy⟩ := Set.mem_iUnion₂.mp (hF_cov hzK)
      refine Set.mem_iUnion₂.mpr ⟨y, hyF, fun i _ ↦ ?_⟩
      dsimp only
      split_ifs with hi
      · have hzi : z i.1 ∈ u y i.1 := hzy i.1 hi
        simpa [z, i.2] using hzi
      · exact Set.mem_univ _
    obtain ⟨U_J, hUJ_spec, hUJ_sub⟩ :=
      exists_pi_open_subset_of_isCompact_finite (fun i : J ↦ hΦ_cpt i.1 x hx) hWJ_open hKJ_sub
    have hev_J : ∀ᶠ x' in 𝓝[s] x, ∀ i : J, Φ i.1 x' ⊆ U_J i := by
      rw [Filter.eventually_all]
      intro i
      exact (hΦ i.1).forall_isOpen x hx (U_J i) (hUJ_spec i).1 (hUJ_spec i).2
    filter_upwards [hev_J] with x' hx' z' hz'
    have hz'_J : (fun i : J ↦ z' i.1) ∈ Set.univ.pi U_J :=
      fun i _ ↦ hx' i (hz' i.1 (Set.mem_univ _))
    obtain ⟨y, hyF, hzy⟩ := Set.mem_iUnion₂.mp (hUJ_sub hz'_J)
    apply hu_sub y
    intro j hj
    have hjJ : j ∈ J := Finset.mem_biUnion.mpr ⟨y, hyF, hj⟩
    have hmem := hzy ⟨j, hjJ⟩ (Set.mem_univ _)
    dsimp only at hmem
    rwa [dite_eq_left (Finset.mem_coe.mp hj)] at hmem
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have h_ev := (hΦ i₀).forall_isOpen x hx ∅ isOpen_empty hi₀.subset
    filter_upwards [h_ev] with x' hx' z' hz'
    exact False.elim (hx' (hz' i₀ (Set.mem_univ _)))

/-- **Aliprantis–Border Product Upper Hemicontinuity (arbitrary indexed product, global)**: for an
arbitrary index type $\iota$, if each coordinate correspondence $\Phi_i : E \to \mathcal{P}(Y_i)$ is
upper hemicontinuous with compact values, then the product correspondence
$x \mapsto \prod_{i \in \iota} \Phi_i(x)$ is upper hemicontinuous. -/
theorem UpperHemicontinuous.pi {ι E : Type*} {Y : ι → Type*} [TopologicalSpace E]
    [∀ i, TopologicalSpace (Y i)] {Φ : ∀ i, E → Set (Y i)}
    (hΦ : ∀ i, UpperHemicontinuous (Φ i)) (hΦ_cpt : ∀ i x, IsCompact (Φ i x)) :
    UpperHemicontinuous (fun x ↦ Set.pi Set.univ fun i ↦ Φ i x) :=
  upperHemicontinuousOn_univ_iff.mp
    (UpperHemicontinuousOn.pi (fun i ↦ (hΦ i).upperHemicontinuousOn Set.univ)
      (fun i x _ ↦ hΦ_cpt i x))

/-- If $K \subseteq E$ is compact and $\Phi : E \to \mathcal{P}(F)$ is upper hemicontinuous on
$K$ with compact values on $K$, then the image union $\bigcup_{x \in K} \Phi(x)$ is compact. -/
theorem UpperHemicontinuousOn.isCompact_biUnion {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {K : Set E} {Φ : E → Set F} (hΦ : UpperHemicontinuousOn Φ K)
    (hK : IsCompact K) (hΦ_cpt : ∀ x ∈ K, IsCompact (Φ x)) :
    IsCompact (⋃ x ∈ K, Φ x) := by
  classical
  refine isCompact_of_finite_subcover fun {ι} 𝒰 hUo hcov ↦ ?_
  have h_loc : ∀ x : K, ∃ (tx : Finset ι) (Vx : Set E),
      IsOpen Vx ∧ x.1 ∈ Vx ∧ (∀ x' ∈ K, x' ∈ Vx → Φ x' ⊆ ⋃ i ∈ tx, 𝒰 i) := fun x ↦ by
    have hΦx_cov : Φ x.1 ⊆ ⋃ i, 𝒰 i := (Set.subset_biUnion_of_mem x.2).trans hcov
    obtain ⟨tx, htx⟩ := (hΦ_cpt x.1 x.2).elim_finite_subcover 𝒰 hUo hΦx_cov
    have hWx_open : IsOpen (⋃ i ∈ tx, 𝒰 i) := _root_.isOpen_biUnion fun i _ ↦ hUo i
    have hev := hΦ.forall_isOpen x.1 x.2 (⋃ i ∈ tx, 𝒰 i) hWx_open htx
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨Vx, hVxsub, hVxo, hxVx⟩ := mem_nhds_iff.mp hev
    exact ⟨tx, Vx, hVxo, hxVx, fun x' hx'K hx'Vx ↦ hVxsub hx'Vx hx'K⟩
  choose tx Vx hVxo hxVx hsub using h_loc
  obtain ⟨b, hb_cov⟩ := hK.elim_finite_subcover Vx hVxo (fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxVx ⟨x, hx⟩⟩)
  refine ⟨b.biUnion tx, ?_⟩
  intro y hy
  obtain ⟨x', hx'K, hyΦ⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨x, hxb, hx'Vx⟩ := Set.mem_iUnion₂.mp (hb_cov hx'K)
  have hyW : y ∈ ⋃ i ∈ tx x, 𝒰 i := hsub x x' hx'K hx'Vx hyΦ
  obtain ⟨i, hitx, hyU⟩ := Set.mem_iUnion₂.mp hyW
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨x, hxb, hitx⟩, hyU⟩

/-- If $K \subseteq E$ is compact and $\Phi : E \to \mathcal{P}(F)$ is globally upper
hemicontinuous with compact values on $K$, then the image union $\bigcup_{x \in K} \Phi(x)$ is
compact. -/
theorem UpperHemicontinuous.isCompact_biUnion {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {K : Set E} {Φ : E → Set F} (hΦ : UpperHemicontinuous Φ)
    (hK : IsCompact K) (hΦ_cpt : ∀ x ∈ K, IsCompact (Φ x)) :
    IsCompact (⋃ x ∈ K, Φ x) :=
  (hΦ.upperHemicontinuousOn K).isCompact_biUnion hK hΦ_cpt

end ProductUhcAndCompactUnion

namespace MaximumTheorem

section SeparationAndNonVacuityWitnesses

/-- Separating counterexample objective $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ taking
value $1$ on the diagonal $v = u$ and $0$ elsewhere. -/
noncomputable def fptCounterexampleFun (p : ℝ × ℝ) : ℝ :=
  if p.2 = p.1 then 1 else 0

/-- Definitional unfolding of `fptCounterexampleFun`. -/
lemma fptCounterexampleFun_def (p : ℝ × ℝ) :
    fptCounterexampleFun p = if p.2 = p.1 then 1 else 0 :=
  rfl

/-- Evaluation of `fptCounterexampleFun` on the diagonal. -/
@[simp]
lemma fptCounterexampleFun_diag (u : ℝ) : fptCounterexampleFun (u, u) = 1 := by
  simp [fptCounterexampleFun]

/-- Evaluation of `fptCounterexampleFun` off the diagonal. -/
lemma fptCounterexampleFun_of_ne {u v : ℝ} (hne : v ≠ u) : fptCounterexampleFun (u, v) = 0 := by
  simp [fptCounterexampleFun, hne]

/-- Upper bound `fptCounterexampleFun p ≤ 1`. -/
lemma fptCounterexampleFun_le_one (p : ℝ × ℝ) : fptCounterexampleFun p ≤ 1 := by
  dsimp only [fptCounterexampleFun]
  split_ifs <;> norm_num

/-- Separating counterexample correspondence $K : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ taking
value $\mathbb{R}$ at $u = 0$ and $\{u\}$ for $u \neq 0$. -/
noncomputable def fptCounterexampleMap (u : ℝ) : Set ℝ :=
  if u = 0 then Set.univ else {u}

/-- Definitional unfolding of `fptCounterexampleMap`. -/
lemma fptCounterexampleMap_def (u : ℝ) :
    fptCounterexampleMap u = if u = 0 then Set.univ else {u} :=
  rfl

/-- Evaluation of `fptCounterexampleMap` at $0$. -/
@[simp]
lemma fptCounterexampleMap_zero : fptCounterexampleMap 0 = Set.univ := by
  simp [fptCounterexampleMap]

/-- Evaluation of `fptCounterexampleMap` away from $0$. -/
lemma fptCounterexampleMap_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    fptCounterexampleMap u = {u} := by
  simp [fptCounterexampleMap, hu]

/-- Every $u \in \mathbb{R}$ belongs to `fptCounterexampleMap u`. -/
lemma mem_fptCounterexampleMap_self (u : ℝ) : u ∈ fptCounterexampleMap u := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [fptCounterexampleMap_of_ne_zero hu]; exact Set.mem_singleton u

/-- The pair `(fptCounterexampleMap, fptCounterexampleFun)` is feasible path transfer lower
semicontinuous on $[0, 1]$. -/
theorem isFeasiblePathTransferLscOn_fptCounterexample :
    IsFeasiblePathTransferLscOn (Set.Icc (0 : ℝ) 1) fptCounterexampleMap fptCounterexampleFun := by
  intro u _ v _ ε hε
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ u, fun u' _ ↦ ?_⟩
  refine ⟨u', mem_fptCounterexampleMap_self u', ?_⟩
  rw [fptCounterexampleFun_diag]
  linarith [fptCounterexampleFun_le_one (u, v)]

/-- The objective `fptCounterexampleFun` is not lower semicontinuous at $(0, 0)$ within
$[0, 1] \times \mathbb{R}$. -/
theorem not_lowerSemicontinuousWithinAt_fptCounterexampleFun_zero :
    ¬ LowerSemicontinuousWithinAt fptCounterexampleFun (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (0, 0) := by
  intro h
  have hlt : (1 / 2 : ℝ) < fptCounterexampleFun (0, 0) := by
    rw [fptCounterexampleFun_diag]
    norm_num
  have hev := h (1 / 2) hlt
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.mp hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hQ
  have h0P : (0 : ℝ) ∈ P := mem_of_mem_nhds hP
  have hδQ : δ / 2 ∈ Q := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  have hmem : (0, δ / 2) ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ) :=
    ⟨⟨le_rfl, zero_le_one⟩, Set.mem_univ _⟩
  have hval : (1 / 2 : ℝ) < fptCounterexampleFun (0, δ / 2) := hPQ ⟨h0P, hδQ⟩ hmem
  rw [fptCounterexampleFun_of_ne (ne_of_gt (half_pos hδ))] at hval
  norm_num at hval

/-- The objective `fptCounterexampleFun` is not lower semicontinuous at $(0, 0)$. -/
theorem not_lowerSemicontinuousAt_fptCounterexampleFun_zero :
    ¬ LowerSemicontinuousAt fptCounterexampleFun (0, 0) :=
  fun h ↦ not_lowerSemicontinuousWithinAt_fptCounterexampleFun_zero
    (h.lowerSemicontinuousWithinAt _)

/-- The correspondence `fptCounterexampleMap` is not lower hemicontinuous on $[0, 1]$. -/
theorem not_lowerHemicontinuousOn_fptCounterexampleMap :
    ¬ LowerHemicontinuousOn fptCounterexampleMap (Set.Icc (0 : ℝ) 1) := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmeet : (fptCounterexampleMap 0 ∩ Set.Ioo (-2 : ℝ) (-1)).Nonempty :=
    ⟨-3 / 2, by simp, by norm_num⟩
  have hev := lowerHemicontinuousWithinAt_iff.mp (h 0 h0) (Set.Ioo (-2 : ℝ) (-1)) isOpen_Ioo hmeet
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  let u' : ℝ := min (1 / 2) (δ / 2)
  have hu'_pos : 0 < u' := lt_min (by norm_num) (half_pos hδ)
  have hu'_Icc : u' ∈ Set.Icc (0 : ℝ) 1 := ⟨hu'_pos.le, (min_le_left _ _).trans (by norm_num)⟩
  have hu'_ball : u' ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu'_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  obtain ⟨v', hv'K, hv'Ioo⟩ := hball hu'_ball hu'_Icc
  rw [fptCounterexampleMap_of_ne_zero hu'_pos.ne', Set.mem_singleton_iff] at hv'K
  subst hv'K
  linarith [hv'Ioo.2]

/-- Nontrivial witness correspondence $K(u) = [-1, 1]$ at $u = 0$ and $[u / 2, 1]$ for $u \neq 0$,
which is upper hemicontinuous with nonempty compact values on $[0, 1]$ yet fails lower
hemicontinuity at $0$. -/
noncomputable def tianZhouWitnessMap (u : ℝ) : Set ℝ :=
  if u = 0 then Set.Icc (-1 : ℝ) 1 else Set.Icc (u / 2) 1

/-- Definitional unfolding of `tianZhouWitnessMap`. -/
lemma tianZhouWitnessMap_def (u : ℝ) :
    tianZhouWitnessMap u = if u = 0 then Set.Icc (-1 : ℝ) 1 else Set.Icc (u / 2) 1 :=
  rfl

/-- Evaluation of `tianZhouWitnessMap` at $0$. -/
@[simp]
lemma tianZhouWitnessMap_zero : tianZhouWitnessMap 0 = Set.Icc (-1 : ℝ) 1 := by
  simp [tianZhouWitnessMap]

/-- Evaluation of `tianZhouWitnessMap` away from $0$. -/
lemma tianZhouWitnessMap_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    tianZhouWitnessMap u = Set.Icc (u / 2) 1 := by
  simp [tianZhouWitnessMap, hu]

/-- Nontrivial witness objective taking value $1$ on $\{(u, v) \mid u \le v \le (u + 1)/2\}$ and
$0$ elsewhere. -/
noncomputable def tianZhouWitnessFun (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ p.2 ∧ p.2 ≤ (p.1 + 1) / 2 then 1 else 0

/-- Definitional unfolding of `tianZhouWitnessFun`. -/
lemma tianZhouWitnessFun_def (p : ℝ × ℝ) :
    tianZhouWitnessFun p = if p.1 ≤ p.2 ∧ p.2 ≤ (p.1 + 1) / 2 then 1 else 0 :=
  rfl

/-- `tianZhouWitnessMap` is upper hemicontinuous on $[0, 1]$. -/
theorem upperHemicontinuousOn_tianZhouWitnessMap :
    UpperHemicontinuousOn tianZhouWitnessMap (Set.Icc (0 : ℝ) 1) := by
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  intro u hu U hUo hKU
  by_cases hu0 : u = 0
  · subst hu0
    filter_upwards [self_mem_nhdsWithin] with u' hu'Icc w hw
    apply hKU
    rw [tianZhouWitnessMap_zero]
    by_cases hu'0 : u' = 0
    · subst hu'0
      simpa [tianZhouWitnessMap] using hw
    · rw [tianZhouWitnessMap_of_ne_zero hu'0] at hw
      exact ⟨by linarith [hu'Icc.1, hw.1], hw.2⟩
  · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo (u / 2)
      (hKU (by rw [tianZhouWitnessMap_of_ne_zero hu0]; exact ⟨le_rfl, by linarith [hu.2]⟩))
    have hev_pos : ∀ᶠ u' in 𝓝[Set.Icc (0 : ℝ) 1] u,
        u' ∈ Set.Ioi (0 : ℝ) ∩ Metric.ball u (2 * δ) :=
      nhdsWithin_le_nhds ((isOpen_Ioi.inter Metric.isOpen_ball).mem_nhds
        ⟨hu_pos, Metric.mem_ball_self (by positivity)⟩)
    filter_upwards [hev_pos] with u' ⟨hu'_pos, hu'_ball⟩ w hw
    rw [tianZhouWitnessMap_of_ne_zero hu'_pos.ne'] at hw
    by_cases hle : u / 2 ≤ w
    · exact hKU (by rw [tianZhouWitnessMap_of_ne_zero hu0]; exact ⟨hle, hw.2⟩)
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu'_ball
      exact ⟨by linarith [hw.1, hu'_ball.1], by linarith [hle]⟩

/-- `tianZhouWitnessMap` is not lower hemicontinuous on $[0, 1]$. -/
theorem not_lowerHemicontinuousOn_tianZhouWitnessMap :
    ¬ LowerHemicontinuousOn tianZhouWitnessMap (Set.Icc (0 : ℝ) 1) := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmeet : (tianZhouWitnessMap 0 ∩ Set.Ioo (-2 : ℝ) 0).Nonempty :=
    ⟨-1 / 2, by simp [tianZhouWitnessMap]; norm_num, by norm_num⟩
  have hev := lowerHemicontinuousWithinAt_iff.mp (h 0 h0) (Set.Ioo (-2 : ℝ) 0) isOpen_Ioo hmeet
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  let u' : ℝ := min 1 (δ / 2)
  have hu'_pos : 0 < u' := lt_min zero_lt_one (half_pos hδ)
  have hu'_Icc : u' ∈ Set.Icc (0 : ℝ) 1 := ⟨hu'_pos.le, min_le_left _ _⟩
  have hu'_ball : u' ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu'_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  obtain ⟨v', hv'K, hv'Ioo⟩ := hball hu'_ball hu'_Icc
  rw [tianZhouWitnessMap_of_ne_zero hu'_pos.ne'] at hv'K
  linarith [hv'K.1, hv'Ioo.2, hu'_pos]

/-- `tianZhouWitnessFun` is globally upper semicontinuous on $\mathbb{R} \times \mathbb{R}$. -/
theorem upperSemicontinuous_tianZhouWitnessFun :
    UpperSemicontinuous tianZhouWitnessFun := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ (p.1 + 1) / 2}
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_fst continuous_snd).inter
      (isClosed_le continuous_snd ((continuous_fst.add continuous_const).div_const 2))
  have h_eq : tianZhouWitnessFun = Set.indicator S (fun _ ↦ (1 : ℝ)) := by
    ext p
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      exact ite_eq_left hp
    · rw [Set.indicator_of_notMem hp]
      exact ite_eq_right hp
  rw [h_eq]
  exact hS_closed.upperSemicontinuous_indicator zero_le_one

/-- `tianZhouWitnessFun` is not lower semicontinuous at $(0, 0)$. -/
theorem not_lowerSemicontinuousAt_tianZhouWitnessFun_zero :
    ¬ LowerSemicontinuousAt tianZhouWitnessFun (0, 0) := by
  intro h
  have hlt : (1 / 2 : ℝ) < tianZhouWitnessFun (0, 0) := by
    simp [tianZhouWitnessFun]
    norm_num
  have hev := h (1 / 2) hlt
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.mp hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hQ
  have h0P : (0 : ℝ) ∈ P := mem_of_mem_nhds hP
  have hnegQ : -(δ / 2) ∈ Q := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  have hval : (1 / 2 : ℝ) < tianZhouWitnessFun (0, -(δ / 2)) := hPQ ⟨h0P, hnegQ⟩
  have hnot : ¬ ((0 : ℝ) ≤ -(δ / 2) ∧ -(δ / 2) ≤ (0 + 1) / 2) := by
    intro ⟨h0le, _⟩
    linarith [half_pos hδ]
  simp only [tianZhouWitnessFun, hnot, ↓reduceIte] at hval
  norm_num at hval

/-- The pair `(tianZhouWitnessMap, tianZhouWitnessFun)` is feasible path transfer lower
semicontinuous on $[0, 1]$. -/
theorem isFeasiblePathTransferLscOn_tianZhouWitness :
    IsFeasiblePathTransferLscOn (Set.Icc (0 : ℝ) 1) tianZhouWitnessMap tianZhouWitnessFun := by
  intro u _ v _ ε hε
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ u, fun u' ⟨hu'Icc, _⟩ ↦ ?_⟩
  refine ⟨u', ?_, ?_⟩
  · by_cases hu'0 : u' = 0
    · subst hu'0; simp [tianZhouWitnessMap]
    · rw [tianZhouWitnessMap_of_ne_zero hu'0]
      exact ⟨by linarith [hu'Icc.1], hu'Icc.2⟩
  · have hf_le : tianZhouWitnessFun (u, v) ≤ 1 := by
      dsimp only [tianZhouWitnessFun]
      split_ifs <;> norm_num
    have hf_u' : tianZhouWitnessFun (u', u') = 1 := by
      simp [tianZhouWitnessFun]
      linarith [hu'Icc.2]
    linarith

/-- On $[0, 1]$, the argmax correspondence `correspondenceArgmax tianZhouWitnessMap
tianZhouWitnessFun` evaluates explicitly to the non-degenerate interval $[u, (u + 1) / 2]$. -/
theorem correspondenceArgmax_tianZhouWitness_eq {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    correspondenceArgmax tianZhouWitnessMap tianZhouWitnessFun u = Set.Icc u ((u + 1) / 2) := by
  have hu_mem_K : u ∈ tianZhouWitnessMap u := by
    by_cases hu0 : u = 0
    · subst hu0; simp [tianZhouWitnessMap]
    · rw [tianZhouWitnessMap_of_ne_zero hu0]
      exact ⟨by linarith [hu.1], hu.2⟩
  have hf_uu : tianZhouWitnessFun (u, u) = 1 := by
    simp [tianZhouWitnessFun]
    linarith [hu.2]
  ext v
  rw [mem_correspondenceArgmax_iff, Set.mem_Icc]
  constructor
  · rintro ⟨_, hvmax⟩
    have h1 : 1 ≤ tianZhouWitnessFun (u, v) := hf_uu ▸ isMaxOn_iff.mp hvmax u hu_mem_K
    by_contra hnot
    simp only [tianZhouWitnessFun, hnot, ↓reduceIte] at h1
    norm_num at h1
  · intro hvIcc
    refine ⟨?_, isMaxOn_iff.mpr fun w _ ↦ ?_⟩
    · by_cases hu0 : u = 0
      · subst hu0
        rw [tianZhouWitnessMap_zero]
        exact ⟨by linarith [hvIcc.1], by linarith [hvIcc.2]⟩
      · rw [tianZhouWitnessMap_of_ne_zero hu0]
        exact ⟨by linarith [hu.1, hvIcc.1], by linarith [hu.2, hvIcc.2]⟩
    · have hfv : tianZhouWitnessFun (u, v) = 1 := by simp [tianZhouWitnessFun, hvIcc]
      rw [hfv]
      dsimp only [tianZhouWitnessFun]
      split_ifs <;> norm_num

/-- Concrete nontrivial positive witness: on $[0, 1]$, `correspondenceArgmax tianZhouWitnessMap
tianZhouWitnessFun` (which maps $u \mapsto [u, (u + 1)/2]$) is upper hemicontinuous. -/
theorem upperHemicontinuousOn_correspondenceArgmax_tianZhouWitness :
    UpperHemicontinuousOn (correspondenceArgmax tianZhouWitnessMap tianZhouWitnessFun)
      (Set.Icc (0 : ℝ) 1) := by
  refine upperHemicontinuousOn_correspondenceArgmax_of_upperSemicontinuous
    upperHemicontinuousOn_tianZhouWitnessMap ?_ ?_
    upperSemicontinuous_tianZhouWitnessFun isFeasiblePathTransferLscOn_tianZhouWitness
  · intro u hu
    by_cases hu0 : u = 0
    · subst hu0; exact ⟨0, by simp [tianZhouWitnessMap]⟩
    · rw [tianZhouWitnessMap_of_ne_zero hu0]
      exact ⟨1, by linarith [hu.1, hu.2], le_rfl⟩
  · intro u _
    by_cases hu0 : u = 0
    · subst hu0; simp [isCompact_Icc]
    · rw [tianZhouWitnessMap_of_ne_zero hu0]; exact isCompact_Icc

end SeparationAndNonVacuityWitnesses

end MaximumTheorem
