module

public import PaperLib.Topology.UniformSpace.ExtendedRealCompression

import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Asymptotic Equicontinuity and Compressed Extended-Real Arzelà–Ascoli Compactness

This module develops asymptotic equicontinuity for sequences of maps into uniform spaces and the
compressed Arzelà–Ascoli sequential compactness theorem for extended real-valued functions:

1. **Asymptotic equicontinuity**: `IsAsymptoticallyEquicontinuousOn` for sequences $F : \mathbb{N}
   \to X \to Y$ into a uniform space $Y$, its pseudometric characterization
   `Metric.isAsymptoticallyEquicontinuousOn_iff`, persistence under subset restriction (`.mono`),
   subsequences (`.comp_strictMono`), and uniform postcomposition
   (`UniformContinuous.comp_isAsymptoticallyEquicontinuousOn`), upgrade to full
   `EquicontinuousOn` under termwise continuity
   (`IsAsymptoticallyEquicontinuousOn.equicontinuousOn`), and examples on $[0, 1]$ separating
   asymptotic equicontinuity from equicontinuity.
2. **Compressed `EReal` Arzelà–Ascoli compactness**: locally uniform subsequential compactness in
   `erealCompression` and pointwise convergence in `EReal` on weakly locally compact
   $\sigma$-compact spaces and closed subsets
   (`exists_subseq_erealCompression_tendstoUniformlyOn_of_equicontinuousOn`,
   `exists_subseq_erealCompression_of_isAsymptoticallyEquicontinuousOn`,
   `exists_subseq_erealCompression_tendstoUniformlyOn_of_isClosed`).

## Main declarations

* `IsAsymptoticallyEquicontinuousOn`, `Metric.isAsymptoticallyEquicontinuousOn_iff`,
  `IsAsymptoticallyEquicontinuousOn.equicontinuousOn`
* `exists_subseq_erealCompression_tendstoUniformlyOn_of_equicontinuousOn`,
  `exists_subseq_erealCompression_of_isAsymptoticallyEquicontinuousOn`,
  `exists_subseq_erealCompression_tendstoUniformlyOn_of_isClosed`
* `exists_isAsymptoticallyEquicontinuousOn`,
  `exists_not_equicontinuousOn_of_isAsymptoticallyEquicontinuousOn`,
  `exists_not_isAsymptoticallyEquicontinuousOn`
-/

section AsymptoticEquicontinuity

open Set Filter Topology
open scoped Uniformity UniformConvergence

/-- A sequence of maps $F : \mathbb{N} \to X \to Y$ into a uniform space $Y$ is *asymptotically
equicontinuous* on $s \subseteq X$ if for every $x \in s$ and every entourage $U \in \mathcal{U}(Y)$
there exist a threshold $N \in \mathbb{N}$ and a neighborhood $V \in \mathcal{N}_s(x)$ such that
$(F_k(x), F_k(y)) \in U$ for all $k \ge N$ and $y \in V$. -/
@[expose] public def IsAsymptoticallyEquicontinuousOn {X Y : Type*} [TopologicalSpace X]
    [UniformSpace Y] (F : ℕ → X → Y) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ U ∈ 𝓤 Y, ∃ N : ℕ, ∀ᶠ y in 𝓝[s] x, ∀ k ≥ N, (F k x, F k y) ∈ U

/-- Unfolding characterization of `IsAsymptoticallyEquicontinuousOn`. -/
public lemma isAsymptoticallyEquicontinuousOn_iff {X Y : Type*} [TopologicalSpace X]
    [UniformSpace Y] {F : ℕ → X → Y} {s : Set X} :
    IsAsymptoticallyEquicontinuousOn F s ↔
      ∀ x ∈ s, ∀ U ∈ 𝓤 Y, ∃ N : ℕ, ∀ᶠ y in 𝓝[s] x, ∀ k ≥ N, (F k x, F k y) ∈ U :=
  Iff.rfl

/-- Pseudometric characterization of `IsAsymptoticallyEquicontinuousOn`: a sequence
$F : \mathbb{N} \to X \to Y$ into a pseudometric space $Y$ is asymptotically equicontinuous on $s$
if and only if for every $x \in s$ and $\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that
$\mathrm{dist}(F_k(y), F_k(x)) < \varepsilon$ for all $k \ge N$ and all $y \in s$ sufficiently
close to $x$. -/
public theorem Metric.isAsymptoticallyEquicontinuousOn_iff {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {F : ℕ → X → Y} {s : Set X} :
    IsAsymptoticallyEquicontinuousOn F s ↔
      ∀ x ∈ s, ∀ ε > 0, ∃ N : ℕ, ∀ᶠ y in 𝓝[s] x, ∀ k ≥ N, dist (F k y) (F k x) < ε := by
  rw [_root_.isAsymptoticallyEquicontinuousOn_iff]; constructor
  · intro h x hx ε hε
    obtain ⟨N, hN⟩ := h x hx {p : Y × Y | dist p.1 p.2 < ε} (Metric.dist_mem_uniformity hε)
    exact ⟨N, hN.mono fun y hy k hk ↦ by rw [dist_comm]; exact hy k hk⟩
  · intro h x hx U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
    obtain ⟨N, hN⟩ := h x hx ε hε
    exact ⟨N, hN.mono fun y hy k hk ↦ hεU (by rw [dist_comm]; exact hy k hk)⟩

/-- Every equicontinuous sequence on $s$ is asymptotically equicontinuous on $s$. -/
public theorem EquicontinuousOn.isAsymptoticallyEquicontinuousOn {X Y : Type*}
    [TopologicalSpace X] [UniformSpace Y] {F : ℕ → X → Y} {s : Set X}
    (h : EquicontinuousOn F s) : IsAsymptoticallyEquicontinuousOn F s :=
  fun x hx U hU ↦ ⟨0, (h x hx U hU).mono fun _ hy k _ ↦ hy k⟩

/-- Asymptotic equicontinuity on $s$ restricts to any subset $t \subseteq s$. -/
public theorem IsAsymptoticallyEquicontinuousOn.mono {X Y : Type*} [TopologicalSpace X]
    [UniformSpace Y] {F : ℕ → X → Y} {s t : Set X} (h : IsAsymptoticallyEquicontinuousOn F s)
    (hts : t ⊆ s) : IsAsymptoticallyEquicontinuousOn F t := fun x hx U hU ↦
  let ⟨N, hN⟩ := h x (hts hx) U hU; ⟨N, Filter.Eventually.filter_mono (nhdsWithin_mono x hts) hN⟩

/-- Passing to a strictly increasing subsequence preserves `IsAsymptoticallyEquicontinuousOn`. -/
public theorem IsAsymptoticallyEquicontinuousOn.comp_strictMono {X Y : Type*} [TopologicalSpace X]
    [UniformSpace Y] {F : ℕ → X → Y} {s : Set X} (h : IsAsymptoticallyEquicontinuousOn F s)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsAsymptoticallyEquicontinuousOn (F ∘ φ) s :=
  fun x hx U hU ↦ let ⟨N, hN⟩ := h x hx U hU
    ⟨N, hN.mono fun _ hy k hk ↦ hy (φ k) (hk.trans (hφ.id_le k))⟩

/-- Postcomposition with a uniformly continuous map preserves `IsAsymptoticallyEquicontinuousOn`. -/
public theorem UniformContinuous.comp_isAsymptoticallyEquicontinuousOn {X Y Z : Type*}
    [TopologicalSpace X] [UniformSpace Y] [UniformSpace Z] {g : Y → Z} {F : ℕ → X → Y}
    {s : Set X} (hg : UniformContinuous g) (h : IsAsymptoticallyEquicontinuousOn F s) :
    IsAsymptoticallyEquicontinuousOn (fun k x ↦ g (F k x)) s := by
  intro x hx U hU; obtain ⟨N, hN⟩ := h x hx _ (hg hU); exact ⟨N, hN⟩

/-- If $F : \mathbb{N} \to X \to Y$ is asymptotically equicontinuous on $s$ and each individual
map $F_k$ is continuous on $s$, then the full sequence $F$ is equicontinuous on $s$. -/
public theorem IsAsymptoticallyEquicontinuousOn.equicontinuousOn {X Y : Type*} [TopologicalSpace X]
    [UniformSpace Y] {F : ℕ → X → Y} {s : Set X}
    (hasymp : IsAsymptoticallyEquicontinuousOn F s) (hcont : ∀ k, ContinuousOn (F k) s) :
    EquicontinuousOn F s := by
  intro x hx U hU
  obtain ⟨N, hN⟩ := hasymp x hx U hU
  have hfin : ∀ m : ℕ, ∀ᶠ y in 𝓝[s] x, ∀ k < m, (F k x, F k y) ∈ U := by
    intro m
    induction m with
    | zero => exact Eventually.of_forall fun _ _ hk ↦ (Nat.not_lt_zero _ hk).elim
    | succ m ih =>
      have hm : ∀ᶠ y in 𝓝[s] x, (F m x, F m y) ∈ U :=
        (hcont m x hx) (mem_nhds_left (F m x) hU)
      refine (ih.and hm).mono fun y ⟨hy_lt, hy_m⟩ k hk ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hy_lt k hlt
      · exact hy_m
  refine ((hfin N).and hN).mono fun y ⟨h_lt, h_ge⟩ k ↦ ?_
  by_cases hk : k < N
  · exact h_lt k hk
  · exact h_ge k (not_lt.mp hk)

/-- There exists a non-constant sequence $F : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ of
continuous strictly increasing maps that is asymptotically equicontinuous on $[0, 1]$. -/
public theorem exists_isAsymptoticallyEquicontinuousOn :
    ∃ (F : ℕ → ℝ → ℝ) (_ : ∀ k, Continuous (F k)) (_ : ∀ k, StrictMono (F k))
      (_ : F 0 1 ≠ F 1 1), IsAsymptoticallyEquicontinuousOn F (Icc 0 1) := by
  refine ⟨fun k x ↦ x / ((k : ℝ) + 1), fun _ ↦ continuous_id.div_const _,
    fun _ _ _ h ↦ div_lt_div_of_pos_right h (by positivity), by norm_num, ?_⟩
  rw [Metric.isAsymptoticallyEquicontinuousOn_iff]; intro x _ ε hε
  refine ⟨0, Metric.mem_nhdsWithin_iff.mpr ⟨ε, hε, fun y ⟨hxy, _⟩ k _ ↦ ?_⟩⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
  exact (div_le_self (abs_nonneg _) hk1).trans_lt
    (by simpa [Real.dist_eq] using Metric.mem_ball.mp hxy)

private lemma exists_pos_mem_Icc_dist_zero_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ Icc (0 : ℝ) 1, 0 < y ∧ dist y 0 < δ := by
  refine ⟨min 1 (δ / 2), ⟨(lt_min zero_lt_one (half_pos hδ)).le, min_le_left _ _⟩,
    lt_min zero_lt_one (half_pos hδ), ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min zero_lt_one (half_pos hδ))]
  exact (min_le_right 1 (δ / 2)).trans_lt (half_lt_self hδ)

/-- Asymptotic equicontinuity is strictly weaker than equicontinuity: there exists a sequence
$F : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ satisfying `IsAsymptoticallyEquicontinuousOn` on
$[0, 1]$ while failing `EquicontinuousOn` on $[0, 1]$. -/
public theorem exists_not_equicontinuousOn_of_isAsymptoticallyEquicontinuousOn :
    ∃ (F : ℕ → ℝ → ℝ) (_ : IsAsymptoticallyEquicontinuousOn F (Icc 0 1)),
      ¬ EquicontinuousOn F (Icc 0 1) := by
  let F : ℕ → ℝ → ℝ := fun k x ↦ if k = 0 then (if x ≤ 0 then 0 else 1) else 0
  have hasymp : IsAsymptoticallyEquicontinuousOn F (Icc 0 1) := by
    rw [Metric.isAsymptoticallyEquicontinuousOn_iff]
    exact fun _ _ _ hε ↦ ⟨1, Eventually.of_forall fun _ k hk ↦ by
      simp [F, Nat.one_le_iff_ne_zero.mp hk, hε]⟩
  refine ⟨F, hasymp, fun heq ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
    (heq.continuousOn 0 0 ⟨le_rfl, zero_le_one⟩) (1 / 2) (by norm_num)
  obtain ⟨y, hy_mem, hy_pos, hy_dist⟩ := exists_pos_mem_Icc_dist_zero_lt hδ
  have hlt := hball hy_mem hy_dist
  simp only [F, ↓reduceIte, le_refl, not_le.mpr hy_pos, Real.dist_eq, sub_zero, abs_one] at hlt
  linarith

/-- There exists a sequence $F : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ of continuous maps
that fails to satisfy `IsAsymptoticallyEquicontinuousOn` on $[0, 1]$. -/
public theorem exists_not_isAsymptoticallyEquicontinuousOn :
    ∃ (F : ℕ → ℝ → ℝ) (_ : ∀ k, Continuous (F k)),
      ¬ IsAsymptoticallyEquicontinuousOn F (Icc 0 1) := by
  refine ⟨fun k x ↦ (k : ℝ) * x, fun _ ↦ continuous_const.mul continuous_id, fun h ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.isAsymptoticallyEquicontinuousOn_iff.mp h) 0 ⟨le_rfl, zero_le_one⟩
    1 zero_lt_one
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hN
  obtain ⟨y, hy_mem, hy_pos, hy_dist⟩ := exists_pos_mem_Icc_dist_zero_lt hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / y)
  have hlt := hball ⟨Metric.mem_ball.mpr hy_dist, hy_mem⟩ (max N M) (le_max_left N M)
  rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg
    (mul_nonneg (Nat.cast_nonneg _) hy_pos.le)] at hlt
  linarith [(div_lt_iff₀ hy_pos).mp (hM.trans_le (Nat.cast_le.mpr (le_max_right N M)))]

/-- **Compressed Extended-Real Arzelà–Ascoli Compactness Theorem**: on any weakly locally compact
$\sigma$-compact space $Z$, if $u : \mathbb{N} \to Z \to \mathrm{EReal}$ has the property that
$\mathrm{erealCompression} \circ u_k$ is equicontinuous on every compact subset $K \subseteq Z$,
then there exist a strictly increasing $\varphi : \mathbb{N} \to \mathbb{N}$ and a continuous map
$u_{\mathrm{lim}} : Z \to \mathrm{EReal}$ such that $\mathrm{erealCompression} \circ u_{\varphi(l)}$
converges locally uniformly on $Z$ and uniformly on every compact $K \subseteq Z$ to
$\mathrm{erealCompression} \circ u_{\mathrm{lim}}$, and $u_{\varphi(l)}(z) \to u_{\mathrm{lim}}(z)$
in `EReal` for every $z \in Z$. -/
public theorem exists_subseq_erealCompression_tendstoUniformlyOn_of_equicontinuousOn
    {Z : Type*} [TopologicalSpace Z] [WeaklyLocallyCompactSpace Z] [SigmaCompactSpace Z]
    {u : ℕ → Z → EReal}
    (heq : ∀ K : Set Z, IsCompact K →
      EquicontinuousOn (fun k z ↦ erealCompression (u k z)) K) :
    ∃ (φ : ℕ → ℕ) (uLim : Z → EReal),
      StrictMono φ ∧ Continuous uLim ∧
      TendstoLocallyUniformly (fun l z ↦ erealCompression (u (φ l) z))
        (fun z ↦ erealCompression (uLim z)) atTop ∧
      (∀ K : Set Z, IsCompact K →
        TendstoUniformlyOn (fun l z ↦ erealCompression (u (φ l) z))
          (fun z ↦ erealCompression (uLim z)) atTop K) ∧
      (∀ z : Z, Tendsto (fun l ↦ u (φ l) z) atTop (𝓝 (uLim z))) := by
  have hcont_comp : ∀ k, Continuous (fun z ↦ erealCompression (u k z)) := fun k ↦
    continuous_iff_continuousAt.mpr fun z ↦ let ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds z
      ((heq K hKc).continuousOn k).continuousAt hKn
  let F : ℕ → C(Z, Icc (-1 : ℝ) 1) := fun k ↦
    ⟨fun z ↦ ⟨erealCompression (u k z), erealCompression_mem_Icc (u k z)⟩,
      (hcont_comp k).subtype_mk _⟩
  have hcl : IsClosedEmbedding
      (ContinuousMap.toUniformOnFunIsCompact :
        C(Z, Icc (-1 : ℝ) 1) → Z →ᵤ[{K | IsCompact K}] Icc (-1 : ℝ) 1) :=
    ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, by
      rw [ContinuousMap.range_toUniformOnFunIsCompact]
      exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith⟩
  have heq_sub : ∀ K : Set Z, IsCompact K → EquicontinuousOn (fun k z ↦ F k z) K := by
    intro K hK z hz U hU
    obtain ⟨V, hV, hVU⟩ := mem_comap.mp hU
    filter_upwards [heq K hK z hz V hV] with w hw k
    exact hVU (hw k)
  have hcomp : IsCompact (closure (range F)) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {K | IsCompact K}) (fun _ hK ↦ hK) hcl
      (s := range F)
      (fun K hK z hz U hU ↦ by
        filter_upwards [heq_sub K hK z hz U hU] with w hw ⟨_, k, rfl⟩
        exact hw k)
      (fun _ _ _ _ ↦ ⟨univ, isCompact_univ, fun _ _ ↦ mem_univ _⟩)
  obtain ⟨g, _, φ, hφ, hlim⟩ := hcomp.isSeqCompact (fun k ↦ subset_closure (mem_range_self k))
  let uLim : Z → EReal := fun z ↦ EReal.homeomorphIccNegOneOne.symm (g z)
  have huLim_cont : Continuous uLim :=
    EReal.homeomorphIccNegOneOne.symm.continuous.comp g.continuous
  have hcomp_uLim : (fun z ↦ erealCompression (uLim z)) = fun z ↦ (g z : ℝ) := by
    funext z; simp [uLim, EReal.homeomorphIccNegOneOne_symm_apply,
      erealCompression_erealDecompression (g z).2]
  have hloc_sub : TendstoLocallyUniformly (fun l z ↦ F (φ l) z) g atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
  have hloc : TendstoLocallyUniformly (fun l z ↦ erealCompression (u (φ l) z))
      (fun z ↦ erealCompression (uLim z)) atTop := by
    rw [hcomp_uLim]
    exact uniformContinuous_subtype_val.comp_tendstoLocallyUniformly hloc_sub
  have hunif_sub := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim
  have hunif : ∀ K : Set Z, IsCompact K →
      TendstoUniformlyOn (fun l z ↦ erealCompression (u (φ l) z))
        (fun z ↦ erealCompression (uLim z)) atTop K := by
    intro K hK
    rw [hcomp_uLim]
    exact uniformContinuous_subtype_val.comp_tendstoUniformlyOn (hunif_sub K hK)
  have hpt : ∀ z : Z, Tendsto (fun l ↦ u (φ l) z) atTop (𝓝 (uLim z)) := fun z ↦
    EReal.isClosedEmbedding_erealCompression.isInducing.tendsto_nhds_iff.mpr
      ((hunif {z} isCompact_singleton).tendsto_at (mem_singleton z))
  exact ⟨φ, uLim, hφ, huLim_cont, hloc, hunif, hpt⟩

/-- **Asymptotically Equicontinuous Extended-Real Arzelà–Ascoli Compactness Theorem**: on any weakly
locally compact $\sigma$-compact space $Z$, if each $u_k : Z \to \mathrm{EReal}$ is continuous and
$\mathrm{erealCompression} \circ u_k$ is asymptotically equicontinuous on every compact subset of
$Z$, then $(u_k)$ admits a subsequence converging locally uniformly in compression and pointwise in
`EReal` to a continuous limit $u_{\mathrm{lim}} : Z \to \mathrm{EReal}$. -/
public theorem exists_subseq_erealCompression_of_isAsymptoticallyEquicontinuousOn
    {Z : Type*} [TopologicalSpace Z] [WeaklyLocallyCompactSpace Z] [SigmaCompactSpace Z]
    {u : ℕ → Z → EReal} (hu : ∀ k, Continuous (u k))
    (hasymp : ∀ K : Set Z, IsCompact K →
      IsAsymptoticallyEquicontinuousOn (fun k z ↦ erealCompression (u k z)) K) :
    ∃ (φ : ℕ → ℕ) (uLim : Z → EReal),
      StrictMono φ ∧ Continuous uLim ∧
      TendstoLocallyUniformly (fun l z ↦ erealCompression (u (φ l) z))
        (fun z ↦ erealCompression (uLim z)) atTop ∧
      (∀ K : Set Z, IsCompact K →
        TendstoUniformlyOn (fun l z ↦ erealCompression (u (φ l) z))
          (fun z ↦ erealCompression (uLim z)) atTop K) ∧
      (∀ z : Z, Tendsto (fun l ↦ u (φ l) z) atTop (𝓝 (uLim z))) :=
  exists_subseq_erealCompression_tendstoUniformlyOn_of_equicontinuousOn fun K hK ↦
    (hasymp K hK).equicontinuousOn fun k ↦ (continuous_erealCompression.comp (hu k)).continuousOn

/-- **Closed-Subset Extended-Real Arzelà–Ascoli Compactness Theorem**: if $S \subseteq Z$ is closed
in a weakly locally compact $\sigma$-compact space $Z$, each $u_k : Z \to \mathrm{EReal}$ is
continuous on $S$, and $\mathrm{erealCompression} \circ u_k$ is asymptotically equicontinuous on
every compact $K \subseteq S$, then there exist a strictly increasing $\varphi : \mathbb{N} \to
\mathbb{N}$ and $u_{\mathrm{lim}} : Z \to \mathrm{EReal}$ continuous on $S$ such that
$\mathrm{erealCompression} \circ u_{\varphi(l)}$ converges uniformly on every compact
$K \subseteq S$ to $\mathrm{erealCompression} \circ u_{\mathrm{lim}}$ and
$u_{\varphi(l)}(z) \to u_{\mathrm{lim}}(z)$ for every $z \in S$. -/
public theorem exists_subseq_erealCompression_tendstoUniformlyOn_of_isClosed
    {Z : Type*} [TopologicalSpace Z] [WeaklyLocallyCompactSpace Z] [SigmaCompactSpace Z]
    {S : Set Z} (hS : IsClosed S) {u : ℕ → Z → EReal}
    (hu : ∀ k, ContinuousOn (u k) S)
    (hasymp : ∀ K : Set Z, K ⊆ S → IsCompact K →
      IsAsymptoticallyEquicontinuousOn (fun k z ↦ erealCompression (u k z)) K) :
    ∃ (φ : ℕ → ℕ) (uLim : Z → EReal),
      StrictMono φ ∧ ContinuousOn uLim S ∧
      (∀ K : Set Z, K ⊆ S → IsCompact K →
        TendstoUniformlyOn (fun l z ↦ erealCompression (u (φ l) z))
          (fun z ↦ erealCompression (uLim z)) atTop K) ∧
      (∀ z ∈ S, Tendsto (fun l ↦ u (φ l) z) atTop (𝓝 (uLim z))) := by
  let : WeaklyLocallyCompactSpace S := hS.weaklyLocallyCompactSpace
  have hS_sigma : IsSigmaCompact S := by
    obtain ⟨K, hKc, hKu⟩ := isSigmaCompact_univ (X := Z)
    exact ⟨fun n ↦ K n ∩ S, fun n ↦ (hKc n).inter_right hS,
      by rw [← iUnion_inter, hKu, univ_inter]⟩
  let : SigmaCompactSpace S := isSigmaCompact_iff_sigmaCompactSpace.mp hS_sigma
  have huS : ∀ k, Continuous (fun x : S ↦ u k x.1) :=
    fun k ↦ continuousOn_iff_continuous_domRestrict.mp (hu k)
  have hasympS : ∀ K : Set S, IsCompact K →
      IsAsymptoticallyEquicontinuousOn (fun k (x : S) ↦ erealCompression (u k x.1)) K := by
    intro K hK x hx U hU
    have hKS : Subtype.val '' K ⊆ S := by rintro _ ⟨y, _, rfl⟩; exact y.2
    have hKc : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    obtain ⟨N, hN⟩ := hasymp (Subtype.val '' K) hKS hKc x.1 (mem_image_of_mem _ hx) U hU
    refine ⟨N, ?_⟩
    have hcont_img : ContinuousWithinAt (Subtype.val : S → Z) K x :=
      continuous_subtype_val.continuousWithinAt
    exact (hcont_img.tendsto_nhdsWithin (mapsTo_image _ _)) hN
  obtain ⟨φ, uLimS, hφ, huLimS_cont, _, hunifS, hptS⟩ :=
    exists_subseq_erealCompression_of_isAsymptoticallyEquicontinuousOn
      huS hasympS
  classical
  let uLim : Z → EReal := fun z ↦ if hz : z ∈ S then uLimS ⟨z, hz⟩ else ⊤
  have huLim_eq : S.domRestrict uLim = uLimS := by ext ⟨z, hz⟩; simp [uLim, hz]
  have huLim_cont : ContinuousOn uLim S :=
    continuousOn_iff_continuous_domRestrict.mpr (huLim_eq ▸ huLimS_cont)
  refine ⟨φ, uLim, hφ, huLim_cont, ?_, ?_⟩
  · intro K hKS hK
    let KS : Set S := Subtype.val ⁻¹' K
    have hKSc : IsCompact KS := hS.isClosedEmbedding_subtypeVal.isCompact_preimage hK
    have hu_unif := hunifS KS hKSc
    intro U hU
    filter_upwards [hu_unif U hU] with l hl z hzK
    have hzS : z ∈ S := hKS hzK
    have hmem : (⟨z, hzS⟩ : S) ∈ KS := hzK
    simpa [uLim, hzS] using hl ⟨z, hzS⟩ hmem
  · exact fun z hzS ↦ by simpa [uLim, hzS] using hptS ⟨z, hzS⟩

end AsymptoticEquicontinuity
