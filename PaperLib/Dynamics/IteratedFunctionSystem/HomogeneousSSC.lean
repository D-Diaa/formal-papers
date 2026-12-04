/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential
public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation

/-!
# Homogeneous Self-Similar Systems Under Strong Separation

This module develops homogeneous contracting similarity iterated function systems, symbolic common
prefix lengths, bi-Lipschitz prefix estimates under the Strong Separation Condition (SSC), the
expanding branch-inverse shift map on the attractor, topological and dynamical conjugacy with
one-sided full Markov shifts, quantitative recurrence set inclusions, and the middle-third Cantor
attractor in Euclidean space, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.IsHomogeneousSimilarityIFS`: predicate for a homogeneous contracting
  similarity IFS with common ratio `r ∈ (0, 1)`.
- `PaperLib.Dynamics.IsHomogeneousSimilarityIFS.attractor`: the unique nonempty compact
  Hutchinson–Barnsley attractor of a finite nonempty homogeneous similarity IFS on a nonempty
  complete metric space.
- `PaperLib.Dynamics.sscCodingHomeomorph`: coding homeomorphism `(ℕ → ι) ≃ₜ K` under SSC.
- `PaperLib.Dynamics.seqCommonPrefixLen`: common prefix length in `ℕ∞` of two sequences in
  `ℕ → ι`.
- `PaperLib.Dynamics.sscShiftMap`: expanding branch-inverse shift map `T : K → K` conjugated
  across `PaperLib.Dynamics.sscCodingHomeomorph`.
- `PaperLib.Dynamics.fullOneSidedHomeomorph`, `PaperLib.Dynamics.sscMarkovHomeomorph`: canonical
  homeomorphisms `OneSidedMarkovSpace (FullRel ι) ≃ₜ (ℕ → ι)` and
  `OneSidedMarkovSpace (FullRel ι) ≃ₜ K`.
- `PaperLib.Dynamics.cantorMap`, `PaperLib.Dynamics.cantorAttractor`: the middle-third Cantor IFS
  and its attractor in `EuclideanSpace ℝ (Fin 1)`.

## Main results

- `PaperLib.Dynamics.IsHomogeneousSimilarityIFS.dist_wordMap_eq`,
  `PaperLib.Dynamics.IsHomogeneousSimilarityIFS.existsUnique_attractor`,
  `PaperLib.Dynamics.IsHomogeneousSimilarityIFS.tendsto_wordMap_seqRestrict`: exact word distance
  scaling, Hutchinson–Barnsley uniqueness, and basepoint-independent coding limits.
- `PaperLib.Dynamics.IsHomogeneousSimilarityIFS.exists_branch_separation_of_ssc`,
  `PaperLib.Dynamics.IsHomogeneousSimilarityIFS.injective_of_isCodingMap_of_ssc`,
  `PaperLib.Dynamics.IsHomogeneousSimilarityIFS.continuous_of_isCodingMap`: uniform branch
  separation, coding injectivity, and coding continuity under SSC.
- `PaperLib.Dynamics.IsHomogeneousSimilarityIFS.exists_ssc_prefix_shift_bound`,
  `PaperLib.Dynamics.IsHomogeneousSimilarityIFS.exists_ssc_seqCommonPrefixLen_bound`: uniform
  bi-Lipschitz prefix shift bounds under SSC.
- `PaperLib.Dynamics.continuous_sscShiftMap`, `PaperLib.Dynamics.measurable_sscShiftMap`,
  `PaperLib.Dynamics.map_sscShiftMap_of_mem_image`,
  `PaperLib.Dynamics.eq_sscShiftMap_of_mem_of_map_eq`,
  `PaperLib.Dynamics.sscMarkovHomeomorph_iterate_oneSidedMarkovShift`: regularity, branch-inverse
  characterization, and full-shift conjugacy of `PaperLib.Dynamics.sscShiftMap`.
- `PaperLib.Dynamics.IsHomogeneousSimilarityIFS.exists_ssc_recurrence_inclusions`: quantitative
  recurrence set inclusions between symbolic shift orbits and the self-similar attractor.
- `PaperLib.Dynamics.isHomogeneousSimilarityIFS_cantorMap`,
  `PaperLib.Dynamics.satisfiesSSC_cantorMap`,
  `PaperLib.Dynamics.exists_nontrivial_isHomogeneousSimilarityIFS_ssc`,
  `PaperLib.Dynamics.exists_nontrivial_not_isHomogeneousSimilarityIFS`: middle-third Cantor
  verification and nontrivial positive and negative witnesses.

## References

- J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. **30** (1981),
  no. 5, 713–747, `doi:10.1512/iumj.1981.30.30055`.
- P. A. P. Moran, *Additive functions of intervals and Hausdorff measure*, Math. Proc. Cambridge
  Philos. Soc. **42** (1946), 15–23, `doi:10.1017/s0305004100022684`.
- K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 2nd ed., John
  Wiley & Sons, 2003, `doi:10.1002/0470013850`.
- G. A. Edgar, *Measure, Topology, and Fractal Geometry*, Undergraduate Texts in Mathematics,
  Springer, 1990, `doi:10.1007/978-1-4757-4134-6`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press, 1995, `doi:10.1017/cbo9780511623813`,
  ISBN `0-521-46576-1`.
-/

public section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped NNReal

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### Section 1: Homogeneous Contracting Similarity IFS -/

section HomogeneousSimilarityIFS

variable {E ι : Type*}

/-- A family of maps $\varphi : \iota \to E \to E$ on a metric space $E$ is a **homogeneous
contracting similarity IFS** with common ratio $r \in \mathbb{R}$ if $0 < r < 1$ and every branch
$\varphi_i$ is a contracting similarity with ratio $r$. -/
@[expose] def IsHomogeneousSimilarityIFS [MetricSpace E] (r : ℝ) (φ : ι → E → E) : Prop :=
  0 < r ∧ r < 1 ∧ ∀ i : ι, IsContractingSimilarity r (φ i)

/-- Definitional unfolding of `PaperLib.Dynamics.IsHomogeneousSimilarityIFS`. -/
lemma isHomogeneousSimilarityIFS_def [MetricSpace E] (r : ℝ) (φ : ι → E → E) :
    IsHomogeneousSimilarityIFS r φ =
      (0 < r ∧ r < 1 ∧ ∀ i : ι, IsContractingSimilarity r (φ i)) := rfl

/-- Characterization of `PaperLib.Dynamics.IsHomogeneousSimilarityIFS`. -/
lemma isHomogeneousSimilarityIFS_iff [MetricSpace E] {r : ℝ} {φ : ι → E → E} :
    IsHomogeneousSimilarityIFS r φ ↔
      0 < r ∧ r < 1 ∧ ∀ i : ι, IsContractingSimilarity r (φ i) := Iff.rfl

/-- Strict positivity $0 < r$ of the common contraction ratio. -/
lemma IsHomogeneousSimilarityIFS.r_pos [MetricSpace E] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) : 0 < r := h.1

/-- Strict sub-unit bound $r < 1$ of the common contraction ratio. -/
lemma IsHomogeneousSimilarityIFS.r_lt_one [MetricSpace E] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) : r < 1 := h.2.1

/-- Each branch of a homogeneous similarity IFS satisfies `Dynamics.IsContractingSimilarity`. -/
lemma IsHomogeneousSimilarityIFS.isContractingSimilarity [MetricSpace E] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) (i : ι) : IsContractingSimilarity r (φ i) := h.2.2 i

/-- Exact distance scaling $\mathrm{dist}(\varphi_i(x), \varphi_i(y)) = r\, \mathrm{dist}(x, y)$. -/
lemma IsHomogeneousSimilarityIFS.dist_eq [MetricSpace E] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) (i : ι) (x y : E) :
    dist (φ i x) (φ i y) = r * dist x y := (h.isContractingSimilarity i).dist_eq x y

/-- Every branch of a homogeneous similarity IFS is $\max(r, 0)$-Lipschitz. -/
lemma IsHomogeneousSimilarityIFS.lipschitzWith [MetricSpace E] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) (i : ι) : LipschitzWith (Real.toNNReal r) (φ i) :=
  (h.isContractingSimilarity i).lipschitzWith

/-- Every branch of a homogeneous similarity IFS is strictly contracting with factor
$\max(r, 0) < 1$. -/
lemma IsHomogeneousSimilarityIFS.contractingWith [MetricSpace E] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) (i : ι) : ContractingWith (Real.toNNReal r) (φ i) :=
  (h.isContractingSimilarity i).contractingWith

/-- Every branch of a homogeneous similarity IFS is continuous. -/
lemma IsHomogeneousSimilarityIFS.continuous [MetricSpace E] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) (i : ι) : Continuous (φ i) :=
  (h.isContractingSimilarity i).continuous

/-- Every branch of a homogeneous similarity IFS is injective. -/
lemma IsHomogeneousSimilarityIFS.injective [MetricSpace E] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) (i : ι) : Function.Injective (φ i) := fun x y hxy ↦
  dist_eq_zero.mp <| (mul_eq_zero.mp (by rw [← h.dist_eq i x y, hxy, dist_self])).resolve_left
    h.r_pos.ne'

/-- A homogeneous similarity IFS is hyperbolic with contraction factor $\max(r, 0) < 1$. -/
lemma IsHomogeneousSimilarityIFS.isHyperbolicIFSWith [MetricSpace E] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) : IsHyperbolicIFSWith (Real.toNNReal r) φ :=
  ⟨Real.toNNReal_lt_one.mpr h.r_lt_one, h.lipschitzWith⟩

/-- A homogeneous similarity IFS satisfies `Dynamics.IsHyperbolicIFS`. -/
lemma IsHomogeneousSimilarityIFS.isHyperbolicIFS [MetricSpace E] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) : IsHyperbolicIFS φ :=
  h.isHyperbolicIFSWith.isHyperbolicIFS

/-- Exact word distance scaling $\mathrm{dist}(\varphi_w(x), \varphi_w(y)) = r^{|w|}
\mathrm{dist}(x, y)$ for all finite words $w \in \iota^*$ and $x, y \in E$. -/
theorem IsHomogeneousSimilarityIFS.dist_wordMap_eq [MetricSpace E] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) (w : Word ι) (x y : E) :
    dist (wordMap φ w x) (wordMap φ w y) = r ^ w.length * dist x y := by
  induction w with
  | nil => simp
  | cons i u ih =>
    simp only [wordMap_cons, Function.comp_apply, List.length_cons, pow_succ']
    rw [h.dist_eq i, ih, mul_assoc]

/-- The unique nonempty compact Hutchinson–Barnsley attractor of a finite nonempty homogeneous
similarity IFS on a nonempty complete metric space. -/
noncomputable def IsHomogeneousSimilarityIFS.attractor [MetricSpace E] [CompleteSpace E]
    [Nonempty E] [Finite ι] [Nonempty ι] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) : NonemptyCompacts E := h.isHyperbolicIFSWith.attractor

/-- Definitional unfolding of `PaperLib.Dynamics.IsHomogeneousSimilarityIFS.attractor`. -/
lemma IsHomogeneousSimilarityIFS.attractor_def [MetricSpace E] [CompleteSpace E] [Nonempty E]
    [Finite ι] [Nonempty ι] {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ) :
    h.attractor = h.isHyperbolicIFSWith.attractor := by rfl

/-- Self-similarity equation $\bigcup_i \varphi_i(K) = K$ for the Hutchinson–Barnsley attractor of
a finite nonempty homogeneous similarity IFS. -/
@[simp] theorem IsHomogeneousSimilarityIFS.iUnion_image_attractor [MetricSpace E] [CompleteSpace E]
    [Nonempty E] [Finite ι] [Nonempty ι] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) :
    (⋃ i : ι, φ i '' (h.attractor : Set E)) = (h.attractor : Set E) := by
  rw [h.attractor_def, IsHyperbolicIFSWith.attractor_eq]
  exact _root_.Dynamics.iUnion_image_attractor h.isHyperbolicIFS

/-- Unique nonempty compact attractor theorem for a finite nonempty homogeneous similarity IFS on a
nonempty complete metric space. -/
theorem IsHomogeneousSimilarityIFS.existsUnique_attractor [MetricSpace E] [CompleteSpace E]
    [Nonempty E] [Finite ι] [Nonempty ι] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) :
    ∃! K : NonemptyCompacts E, (⋃ i : ι, φ i '' (K : Set E)) = (K : Set E) :=
  ⟨h.attractor, h.iUnion_image_attractor, fun K hK ↦ by
    rw [h.attractor_def, IsHyperbolicIFSWith.attractor_eq]
    exact eq_attractor_of_iUnion_image_eq h.isHyperbolicIFS hK⟩

/-- **Basepoint-independent coding limit**: for any homogeneous similarity IFS $\varphi$, compact
set $K \subseteq E$, coding map $\pi : (\mathbb{N} \to \iota) \to E$ for $(\varphi, K)$, and
arbitrary basepoint $x_0 \in E$, $\varphi_{[\omega]_n}(x_0) \to \pi(\omega)$ as $n \to \infty$. -/
theorem IsHomogeneousSimilarityIFS.tendsto_wordMap_seqRestrict [MetricSpace E] {r : ℝ}
    {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} (hK : IsCompact K)
    {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) (x₀ : E) (ω : ℕ → ι) :
    Tendsto (fun n : ℕ ↦ wordMap φ (seqRestrict ω n) x₀) atTop (𝓝 (π ω)) := by
  have hbdd : BddAbove ((fun y : E ↦ dist x₀ y) '' K) :=
    (hK.image (continuous_const.dist continuous_id)).bddAbove
  let M : ℝ := sSup ((fun y : E ↦ dist x₀ y) '' K)
  have htend : Tendsto (fun n : ℕ ↦ r ^ n * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.r_pos.le h.r_lt_one).mul_const M
  refine tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun _ ↦ dist_nonneg)
      fun n ↦ ?_
  obtain ⟨y, hyK, hy_eq⟩ := hπ.mem_ifsCell_seqRestrict ω n
  rw [← hy_eq, h.dist_wordMap_eq, length_seqRestrict]
  exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨y, hyK, rfl⟩) (pow_nonneg h.r_pos.le n)

/-- Specialization of `PaperLib.Dynamics.IsHomogeneousSimilarityIFS.tendsto_wordMap_seqRestrict` at
$0$. -/
theorem IsHomogeneousSimilarityIFS.tendsto_wordMap_seqRestrict_zero [MetricSpace E] [Zero E]
    {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} (hK : IsCompact K)
    {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) (ω : ℕ → ι) :
    Tendsto (fun n : ℕ ↦ wordMap φ (seqRestrict ω n) 0) atTop (𝓝 (π ω)) :=
  h.tendsto_wordMap_seqRestrict hK hπ 0 ω

end HomogeneousSimilarityIFS

/-! ### Section 2: Strong Separation Condition, Branch Separation, and Coding Homeomorphism -/

section CodingHomeomorph

variable {E ι : Type*}

private lemma seqRestrict_congr {ω τ : ℕ → ι} {n : ℕ} (h : ∀ k < n, ω k = τ k) :
    seqRestrict ω n = seqRestrict τ n := by
  induction n generalizing ω τ with
  | zero => rfl
  | succ n ih =>
    rw [seqRestrict_succ, seqRestrict_succ, h 0 (Nat.zero_lt_succ n),
      ih (ω := seqShift ω) (τ := seqShift τ) fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk)]

private lemma seqRestrict_getElem_eq {ω : ℕ → ι} {n k : ℕ} (hk : k < n) :
    (seqRestrict ω n)[k]'(by simpa using hk) = ω k := by
  induction n generalizing ω k with
  | zero => omega
  | succ n ih => cases k with | zero => rfl | succ k => simp [ih (Nat.succ_lt_succ_iff.mp hk)]

/-- **Uniform branch separation under SSC**: over a finite nontrivial alphabet $\iota$, if a
homogeneous similarity IFS $\varphi$ satisfies `Dynamics.SatisfiesSSC` on $K$, then there exists
$\delta > 0$ separating every pair of distinct branch images $\varphi_i(K)$ and $\varphi_j(K)$. -/
theorem IsHomogeneousSimilarityIFS.exists_branch_separation_of_ssc [MetricSpace E] [Finite ι]
    [Nontrivial ι] {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ) {K : Set E}
    (hssc : SatisfiesSSC φ K) :
    ∃ δ > 0, ∀ i j : ι, i ≠ j → ∀ x ∈ φ i '' K, ∀ y ∈ φ j '' K, δ ≤ dist x y := by
  cases nonempty_fintype ι; classical
  have hpair : ∀ p : ι × ι, p.1 ≠ p.2 → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ φ p.1 '' K, ∀ y ∈ φ p.2 '' K, δ ≤ dist x y := fun p hp ↦ by
    have hc : ∀ i : ι, IsCompact (φ i '' K) := fun i ↦ hssc.isCompact.image (h.continuous i)
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := ((hc p.1).prod (hc p.2)).exists_isMinOn
      ((hssc.nonempty.image _).prod (hssc.nonempty.image _)) continuous_dist.continuousOn
    exact ⟨dist x₀ y₀, dist_pos.mpr fun heq ↦
      Set.disjoint_left.mp (hssc.pairwise_disjoint hp) hx₀ (heq ▸ hy₀),
      fun x hx y hy ↦ hmin (show (x, y) ∈ _ from ⟨hx, hy⟩)⟩
  let S : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne ι
  have hS : S.Nonempty := ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij₀⟩⟩
  choose δ hδ_pos hδ_le using fun p : {p : ι × ι // p ∈ S} ↦ hpair p.1 (Finset.mem_filter.mp p.2).2
  refine ⟨S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) δ,
    (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ_pos p, fun i j hij x hx y hy ↦ ?_⟩
  have hpS : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  exact (Finset.inf'_le δ (Finset.mem_attach S ⟨(i, j), hpS⟩)).trans
    (hδ_le ⟨(i, j), hpS⟩ x hx y hy)

/-- Under `Dynamics.SatisfiesSSC`, any symbolic coding map $\pi : (\mathbb{N} \to \iota) \to E$ for
$(\varphi, K)$ is injective. -/
theorem IsHomogeneousSimilarityIFS.injective_of_isCodingMap_of_ssc [MetricSpace E] {r : ℝ}
    {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} (hssc : SatisfiesSSC φ K)
    {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) : Function.Injective π := by
  have hstep : ∀ {ω τ : ℕ → ι}, π ω = π τ → ω 0 = τ 0 ∧ π (seqShift ω) = π (seqShift τ) := by
    intro ω τ hωτ
    have h1 : φ (ω 0) (π (seqShift ω)) = π ω := by
      rw [← hπ.map_seqPrepend, seqPrepend_zero_seqShift]
    have h2 : φ (τ 0) (π (seqShift τ)) = π τ := by
      rw [← hπ.map_seqPrepend, seqPrepend_zero_seqShift]
    have heq : φ (ω 0) (π (seqShift ω)) = φ (τ 0) (π (seqShift τ)) := by rw [h1, h2, hωτ]
    have hi : ω 0 = τ 0 := by
      by_contra hne
      exact Set.disjoint_left.mp (hssc.pairwise_disjoint hne)
        ⟨π (seqShift ω), hπ.mem_attractor _, rfl⟩ ⟨π (seqShift τ), hπ.mem_attractor _, heq.symm⟩
    exact ⟨hi, h.injective (ω 0) (by rwa [← hi] at heq)⟩
  intro ω τ hωτ
  have hiter : ∀ n : ℕ, π (seqShift^[n] ω) = π (seqShift^[n] τ) := fun n ↦ by
    induction n with
    | zero => simpa using hωτ
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact (hstep ih).2
  exact funext fun n ↦ by simpa using (hstep (hiter n)).1

/-- Continuity of any symbolic coding map $\pi : (\mathbb{N} \to \iota) \to E$ for a homogeneous
similarity IFS over a discrete alphabet $\iota$ onto a compact set $K$. -/
@[fun_prop]
theorem IsHomogeneousSimilarityIFS.continuous_of_isCodingMap [MetricSpace E] [TopologicalSpace ι]
    [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ) {K : Set E}
    (hK : IsCompact K) {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) : Continuous π := by
  refine continuous_iff_continuousAt.mpr fun ω ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  have htend : Tendsto (fun n : ℕ ↦ r ^ n * Metric.diam K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.r_pos.le h.r_lt_one).mul_const
      (Metric.diam K)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  have hω_mem : ω ∈ PiNat.wordCylinder (seqRestrict ω N) := PiNat.mem_wordCylinder_iff.mpr
    fun k hk ↦ (seqRestrict_getElem_eq (by simpa [length_seqRestrict] using hk)).symm
  refine Filter.mem_of_superset
      ((PiNat.isOpen_wordCylinder (seqRestrict ω N)).mem_nhds hω_mem) fun τ hτ ↦ ?_
  have hτ_eq : seqRestrict τ N = seqRestrict ω N := seqRestrict_congr fun k hk ↦
    (PiNat.mem_wordCylinder_iff.mp hτ k (by simpa [length_seqRestrict] using hk)).trans
      (seqRestrict_getElem_eq hk)
  have hdist := Metric.dist_le_diam_of_mem
    (isCompact_ifsCell h.continuous hK (seqRestrict ω N)).isBounded
    (hτ_eq ▸ hπ.mem_ifsCell_seqRestrict τ N) (hπ.mem_ifsCell_seqRestrict ω N)
  have hdiam := diam_ifsCell_le h.isHyperbolicIFSWith hK.isBounded (seqRestrict ω N)
  rw [length_seqRestrict, Real.coe_toNNReal r h.r_pos.le] at hdiam
  exact (hdist.trans hdiam).trans_lt (hN N le_rfl)

/-- **Coding Homeomorphism under Strong Separation**: for a homogeneous similarity IFS $\varphi$
over a finite discrete alphabet $\iota$ satisfying `Dynamics.SatisfiesSSC` on $K$ with coding map
$\pi$, $\pi$ restricts to a homeomorphism $(\mathbb{N} \to \iota) \simeq_t K$. -/
noncomputable def sscCodingHomeomorph [MetricSpace E] [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ)
    {K : Set E} (hssc : SatisfiesSSC φ K) {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) :
    (ℕ → ι) ≃ₜ K :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun ω : ℕ → ι ↦ (⟨π ω, hπ.mem_attractor ω⟩ : K))
      ⟨fun _ _ hωτ ↦ h.injective_of_isCodingMap_of_ssc hssc hπ
          (congrArg (Subtype.val : K → E) hωτ),
        fun ⟨_, hx⟩ ↦ let ⟨ω, hω⟩ := hπ.range_eq ▸ hx; ⟨ω, Subtype.ext hω⟩⟩)
    ((h.continuous_of_isCodingMap hssc.isCompact hπ).subtype_mk hπ.mem_attractor)

/-- Definitional unfolding of `PaperLib.Dynamics.sscCodingHomeomorph`. -/
lemma sscCodingHomeomorph_def [MetricSpace E] [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ) {K : Set E}
    (hssc : SatisfiesSSC φ K) {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) :
    sscCodingHomeomorph h hssc hπ =
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective (fun ω : ℕ → ι ↦ (⟨π ω, hπ.mem_attractor ω⟩ : K))
          ⟨fun _ _ hωτ ↦ h.injective_of_isCodingMap_of_ssc hssc hπ
              (congrArg (Subtype.val : K → E) hωτ),
            fun ⟨_, hx⟩ ↦ let ⟨ω, hω⟩ := hπ.range_eq ▸ hx; ⟨ω, Subtype.ext hω⟩⟩)
        ((h.continuous_of_isCodingMap hssc.isCompact hπ).subtype_mk hπ.mem_attractor) := by rfl

/-- Coerced application of `PaperLib.Dynamics.sscCodingHomeomorph` equals $\pi(\omega)$. -/
@[simp, grind =] lemma coe_sscCodingHomeomorph_apply [MetricSpace E] [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} (hssc : SatisfiesSSC φ K)
    {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) (ω : ℕ → ι) :
    (sscCodingHomeomorph h hssc hπ ω : E) = π ω := by rfl

/-- Left-inverse cancellation of `PaperLib.Dynamics.sscCodingHomeomorph.symm` on `⟨π ω, hω⟩`. -/
@[simp, grind =] lemma sscCodingHomeomorph_symm_mk [MetricSpace E] [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} (hssc : SatisfiesSSC φ K)
    {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) (ω : ℕ → ι) (hω : π ω ∈ K) :
    (sscCodingHomeomorph h hssc hπ).symm ⟨π ω, hω⟩ = ω :=
  (sscCodingHomeomorph h hssc hπ).symm_apply_apply ω

/-- Applying the coding map $\pi$ to `(sscCodingHomeomorph h hssc hπ).symm x` recovers $x$. -/
lemma codingMap_sscCodingHomeomorph_symm [MetricSpace E] [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ)
    {K : Set E} (hssc : SatisfiesSSC φ K) {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) (x : K) :
    π ((sscCodingHomeomorph h hssc hπ).symm x) = (x : E) :=
  congrArg Subtype.val ((sscCodingHomeomorph h hssc hπ).apply_symm_apply x)

end CodingHomeomorph

/-! ### Section 3: Common Prefix Length and Bi-Lipschitz Prefix Estimates -/

section CommonPrefixAndBiLipschitz

variable {E ι : Type*}

/-- The **common prefix length** $|\omega \wedge \tau| \in \mathbb{N}_\infty$ of two infinite
sequences $\omega, \tau : \mathbb{N} \to \iota$, defined as $\inf \{k \in \mathbb{N} : \omega_k \ne
\tau_k\}$ (equal to $\top$ when $\omega = \tau$). -/
noncomputable def seqCommonPrefixLen (ω τ : ℕ → ι) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ k : ℕ, n = k ∧ ω k ≠ τ k}

/-- Definitional unfolding of `PaperLib.Dynamics.seqCommonPrefixLen`. -/
lemma seqCommonPrefixLen_def (ω τ : ℕ → ι) :
    seqCommonPrefixLen ω τ = sInf {n : ℕ∞ | ∃ k : ℕ, n = k ∧ ω k ≠ τ k} := by rfl

/-- Reflexivity $|\omega \wedge \omega| = \top$ of `PaperLib.Dynamics.seqCommonPrefixLen`. -/
@[simp, grind =] theorem seqCommonPrefixLen_self (ω : ℕ → ι) : seqCommonPrefixLen ω ω = ⊤ := by
  simp [seqCommonPrefixLen_def]

/-- Symmetry $|\omega \wedge \tau| = |\tau \wedge \omega|$ of
`PaperLib.Dynamics.seqCommonPrefixLen`. -/
theorem seqCommonPrefixLen_symm (ω τ : ℕ → ι) : seqCommonPrefixLen ω τ = seqCommonPrefixLen τ ω :=
  by simp only [seqCommonPrefixLen_def, ne_comm]

/-- Order characterization: $(m : \mathbb{N}_\infty) \le |\omega \wedge \tau|$ if and only if
$\omega$ and $\tau$ agree on their first $m$ coordinates. -/
theorem coe_le_seqCommonPrefixLen_iff {ω τ : ℕ → ι} {m : ℕ} :
    (m : ℕ∞) ≤ seqCommonPrefixLen ω τ ↔ ∀ k < m, ω k = τ k := by
  rw [seqCommonPrefixLen_def, le_sInf_iff]
  refine ⟨fun h k hk ↦ by by_contra hne; exact (Nat.cast_lt.mpr hk).not_ge (h k ⟨k, rfl, hne⟩),
    ?_⟩
  rintro h _ ⟨k, rfl, hne⟩
  exact Nat.cast_le.mpr (not_lt.mp fun hk ↦ hne (h k hk))

/-- Equality characterization: $|\omega \wedge \tau| = \top$ if and only if $\omega = \tau$. -/
@[simp, grind =] theorem seqCommonPrefixLen_eq_top_iff {ω τ : ℕ → ι} :
    seqCommonPrefixLen ω τ = ⊤ ↔ ω = τ :=
  ⟨fun h ↦ funext fun k ↦ coe_le_seqCommonPrefixLen_iff.mp (h ▸ le_top) k (Nat.lt_succ_self k),
    fun h ↦ h ▸ seqCommonPrefixLen_self _⟩

/-- For distinct sequences $\omega \ne \tau$, $|\omega \wedge \tau| = (\mathrm{firstDiff}\,\omega\,
\tau : \mathbb{N}_\infty)$. -/
theorem seqCommonPrefixLen_eq_firstDiff_of_ne {ω τ : ℕ → ι} (hne : ω ≠ τ) :
    seqCommonPrefixLen ω τ = (PiNat.firstDiff ω τ : ℕ∞) :=
  le_antisymm (seqCommonPrefixLen_def ω τ ▸ sInf_le ⟨_, rfl, PiNat.apply_firstDiff_ne hne⟩)
    (coe_le_seqCommonPrefixLen_iff.mpr fun _ hk ↦ PiNat.apply_eq_of_lt_firstDiff hk)

private lemma ssc_prefix_of_dist_le [MetricSpace E] {r δ : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π)
    (hδ_sep : ∀ i j : ι, i ≠ j → ∀ x ∈ φ i '' K, ∀ y ∈ φ j '' K, δ ≤ dist x y)
    {N : ℕ} (hN_δ : r ^ N ≤ δ) {ω τ : ℕ → ι} {t : ℝ} (hdist : dist (π ω) (π τ) ≤ r ^ t)
    {k : ℕ} (hk : (k : ℤ) < Int.floor t - (N : ℤ)) : ω k = τ k := by
  by_cases hne : ω = τ
  · rw [hne]
  · -- Step 1: At the first differing coordinate m, shifted images lie in distinct branches.
    let m : ℕ := PiNat.firstDiff ω τ
    have hres : seqRestrict τ m = seqRestrict ω m :=
      seqRestrict_congr fun j hj ↦ (PiNat.apply_eq_of_lt_firstDiff hj).symm
    have hmem_shift : ∀ z : ℕ → ι, π (seqShift^[m] z) ∈ φ (z m) '' K := fun z ↦
      ⟨π (seqShift (seqShift^[m] z)), hπ.mem_attractor _, by
        rw [← hπ.map_seqPrepend, ← show seqShift^[m] z 0 = z m by simp,
          seqPrepend_zero_seqShift]⟩
    have hsep : δ ≤ dist (π (seqShift^[m] ω)) (π (seqShift^[m] τ)) :=
      hδ_sep (ω m) (τ m) (PiNat.apply_firstDiff_ne hne) _ (hmem_shift ω) _ (hmem_shift τ)
    -- Step 2: Homogeneous scaling bounds r ^ (N + m) ≤ r ^ t, forcing ⌊t⌋ - N ≤ m.
    have hscale : dist (π ω) (π τ) =
        r ^ m * dist (π (seqShift^[m] ω)) (π (seqShift^[m] τ)) := by
      conv_lhs =>
        rw [← seqAppendWord_seqRestrict_seqShift ω m,
          ← seqAppendWord_seqRestrict_seqShift τ m, hres,
          hπ.map_seqAppendWord, hπ.map_seqAppendWord, h.dist_wordMap_eq, length_seqRestrict]
    have hpow_le : r ^ (N + m) ≤ r ^ t := by
      calc r ^ (N + m) = r ^ m * r ^ N := by rw [pow_add, mul_comm]
        _ ≤ r ^ m * δ := mul_le_mul_of_nonneg_left hN_δ (pow_nonneg h.r_pos.le m)
        _ ≤ r ^ m * dist (π (seqShift^[m] ω)) (π (seqShift^[m] τ)) :=
          mul_le_mul_of_nonneg_left hsep (pow_nonneg h.r_pos.le m)
        _ = dist (π ω) (π τ) := hscale.symm
        _ ≤ r ^ t := hdist
    have ht_le : t ≤ ((N + m : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast r (N + m)] at hpow_le
      exact (Real.rpow_le_rpow_left_iff_of_base_lt_one h.r_pos h.r_lt_one).mp hpow_le
    have hfloor : Int.floor t ≤ (N : ℤ) + (m : ℤ) := by
      have hf_real : (Int.floor t : ℝ) ≤ ((N + m : ℕ) : ℝ) := (Int.floor_le t).trans ht_le
      exact_mod_cast hf_real
    exact PiNat.apply_eq_of_lt_firstDiff (by omega : k < m)

private lemma ssc_dist_le_of_prefix [MetricSpace E] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} (hK : IsCompact K) {π : (ℕ → ι) → E}
    (hπ : IsCodingMap φ K π) {N : ℕ} (hN_ge : 1 ≤ N)
    (hN_diam : r ^ (N - 1) * Metric.diam K ≤ 1) {ω τ : ℕ → ι} {t : ℝ}
    (hagree : ∀ k : ℕ, (k : ℤ) < Int.floor t + (N : ℤ) → ω k = τ k) :
    dist (π ω) (π τ) ≤ r ^ t := by
  by_cases hpos : 0 ≤ Int.floor t + (N : ℤ)
  · -- Case 1: ⌊t⌋ + N ≥ 0; both points share the level-M cylinder with M = (⌊t⌋ + N).toNat.
    let M : ℕ := (Int.floor t + (N : ℤ)).toNat
    have hM_eq : (M : ℤ) = Int.floor t + (N : ℤ) := Int.toNat_of_nonneg hpos
    have hres : seqRestrict τ M = seqRestrict ω M :=
      seqRestrict_congr fun k hk ↦ (hagree k (by omega)).symm
    have hdist_M : dist (π ω) (π τ) ≤ r ^ M * Metric.diam K := by
      have hd := Metric.dist_le_diam_of_mem
        (isCompact_ifsCell h.continuous hK (seqRestrict ω M)).isBounded
        (hπ.mem_ifsCell_seqRestrict ω M) (hres ▸ hπ.mem_ifsCell_seqRestrict τ M)
      have hdiam := diam_ifsCell_le h.isHyperbolicIFSWith hK.isBounded (seqRestrict ω M)
      rw [length_seqRestrict, Real.coe_toNNReal r h.r_pos.le] at hdiam
      exact hd.trans hdiam
    have ht_lt : t - 1 ≤ (Int.floor t : ℝ) := (Int.sub_one_lt_floor t).le
    have hM_real : t + (N : ℝ) - 1 ≤ (M : ℝ) := by
      have hcast : (M : ℝ) = (Int.floor t : ℝ) + (N : ℝ) := by exact_mod_cast hM_eq
      linarith
    have hexp : r ^ (M : ℝ) ≤ r ^ t * r ^ (N - 1) := by
      calc r ^ (M : ℝ)
          ≤ r ^ (t + (N : ℝ) - 1) :=
            Real.rpow_le_rpow_of_exponent_ge h.r_pos h.r_lt_one.le hM_real
        _ = r ^ t * r ^ ((N - 1 : ℕ) : ℝ) := by
            rw [show t + (N : ℝ) - 1 = t + ((N - 1 : ℕ) : ℝ) by
              rw [Nat.cast_sub hN_ge]; ring, Real.rpow_add h.r_pos]
        _ = r ^ t * r ^ (N - 1) := by rw [Real.rpow_natCast]
    calc dist (π ω) (π τ)
        ≤ r ^ M * Metric.diam K := hdist_M
      _ = r ^ (M : ℝ) * Metric.diam K := by rw [Real.rpow_natCast]
      _ ≤ (r ^ t * r ^ (N - 1)) * Metric.diam K :=
          mul_le_mul_of_nonneg_right hexp Metric.diam_nonneg
      _ = r ^ t * (r ^ (N - 1) * Metric.diam K) := mul_assoc _ _ _
      _ ≤ r ^ t * 1 := mul_le_mul_of_nonneg_left hN_diam (Real.rpow_pos_of_pos h.r_pos t).le
      _ = r ^ t := mul_one _
  · -- Case 2: ⌊t⌋ + N < 0; t ≤ -(N - 1) so the global diameter bound suffices.
    push Not at hpos
    have ht_le : t ≤ -(N : ℝ) := by
      have hf : Int.floor t ≤ -(N : ℤ) - 1 := by omega
      have hlt := (Int.lt_floor_add_one t).le
      have hf_real : (Int.floor t : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast hf
      linarith
    have ht_exp : t ≤ -((N - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hN_ge]; linarith
    have hdiam_le : dist (π ω) (π τ) ≤ Metric.diam K :=
      Metric.dist_le_diam_of_mem hK.isBounded (hπ.mem_attractor ω) (hπ.mem_attractor τ)
    have hrt_ge : r ^ (-(N - 1 : ℕ) : ℝ) ≤ r ^ t :=
      Real.rpow_le_rpow_of_exponent_ge h.r_pos h.r_lt_one.le ht_exp
    have hpow_pos : 0 < r ^ (N - 1) := pow_pos h.r_pos _
    calc dist (π ω) (π τ)
        ≤ Metric.diam K := hdiam_le
      _ = r ^ (-(N - 1 : ℕ) : ℝ) * (r ^ (N - 1) * Metric.diam K) := by
          rw [Real.rpow_neg h.r_pos.le, Real.rpow_natCast, ← mul_assoc,
            inv_mul_cancel₀ hpow_pos.ne', one_mul]
      _ ≤ r ^ (-(N - 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hN_diam (Real.rpow_pos_of_pos h.r_pos _).le
      _ = r ^ (-(N - 1 : ℕ) : ℝ) := mul_one _
      _ ≤ r ^ t := hrt_ge

/-- **Uniform Bi-Lipschitz Prefix Shift Bound**: for a finite homogeneous similarity IFS $\varphi$
satisfying `Dynamics.SatisfiesSSC` on $K$ with coding map $\pi$, there exists $N \in \mathbb{N}$
depending only on $(\varphi, K)$ such that for all $\omega, \tau : \mathbb{N} \to \iota$ and
$t \in \mathbb{R}$:
1. $\mathrm{dist}(\pi(\omega), \pi(\tau)) \le r^t \implies \forall k \in \mathbb{N},\; (k :
   \mathbb{Z}) < \lfloor t \rfloor - N \implies \omega_k = \tau_k$, and
2. $(\forall k \in \mathbb{N},\; (k : \mathbb{Z}) < \lfloor t \rfloor + N \implies \omega_k =
   \tau_k) \implies \mathrm{dist}(\pi(\omega), \pi(\tau)) \le r^t$. -/
theorem IsHomogeneousSimilarityIFS.exists_ssc_prefix_shift_bound [MetricSpace E]
    [Finite ι] {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ)
    {K : Set E} (hssc : SatisfiesSSC φ K) {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) :
    ∃ N : ℕ,
      (∀ (ω τ : ℕ → ι) (t : ℝ), dist (π ω) (π τ) ≤ r ^ t →
        ∀ k : ℕ, (k : ℤ) < Int.floor t - (N : ℤ) → ω k = τ k) ∧
      (∀ (ω τ : ℕ → ι) (t : ℝ),
        (∀ k : ℕ, (k : ℤ) < Int.floor t + (N : ℤ) → ω k = τ k) →
        dist (π ω) (π τ) ≤ r ^ t) := by
  by_cases hsub : Subsingleton ι
  · exact ⟨0, fun ω τ _ _ k _ ↦ Subsingleton.elim _ _, fun ω τ t _ ↦ by
      rw [show ω = τ from funext fun _ ↦ Subsingleton.elim _ _, dist_self]
      exact (Real.rpow_pos_of_pos h.r_pos t).le⟩
  · -- Step 1: Choose N from uniform branch separation δ > 0 and attractor diameter.
    have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨δ, hδ_pos, hδ_sep⟩ := h.exists_branch_separation_of_ssc hssc
    obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one hδ_pos h.r_lt_one
    obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one
      (inv_pos.mpr (add_pos_of_nonneg_of_pos (Metric.diam_nonneg (s := K)) zero_lt_one))
      h.r_lt_one
    let N : ℕ := max N₁ (N₂ + 1)
    have hN_δ : r ^ N ≤ δ :=
      (pow_le_pow_of_le_one h.r_pos.le h.r_lt_one.le (le_max_left N₁ (N₂ + 1))).trans hN₁.le
    have hN_diam : r ^ (N - 1) * Metric.diam K ≤ 1 := by
      have hsub_le : N₂ ≤ N - 1 := by omega
      have hpow : r ^ (N - 1) ≤ (Metric.diam K + 1)⁻¹ :=
        (pow_le_pow_of_le_one h.r_pos.le h.r_lt_one.le hsub_le).trans hN₂.le
      have hpos : 0 < Metric.diam K + 1 := add_pos_of_nonneg_of_pos Metric.diam_nonneg zero_lt_one
      calc r ^ (N - 1) * Metric.diam K
          ≤ r ^ (N - 1) * (Metric.diam K + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg h.r_pos.le _)
        _ ≤ (Metric.diam K + 1)⁻¹ * (Metric.diam K + 1) :=
            mul_le_mul_of_nonneg_right hpow hpos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    -- Step 2: Assemble both bi-Lipschitz prefix bounds from the two helpers.
    exact ⟨N, fun ω τ t hdist k hk ↦ ssc_prefix_of_dist_le h hπ hδ_sep hN_δ hdist hk,
      fun ω τ t hagree ↦ ssc_dist_le_of_prefix h hssc.isCompact hπ (by omega) hN_diam hagree⟩

/-- Reformulation of `PaperLib.Dynamics.IsHomogeneousSimilarityIFS.exists_ssc_prefix_shift_bound`
in terms of `PaperLib.Dynamics.seqCommonPrefixLen` in $\mathbb{N}_\infty$. -/
theorem IsHomogeneousSimilarityIFS.exists_ssc_seqCommonPrefixLen_bound [MetricSpace E]
    [Finite ι] {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ)
    {K : Set E} (hssc : SatisfiesSSC φ K) {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) :
    ∃ N : ℕ,
      (∀ (ω τ : ℕ → ι) (t : ℝ), dist (π ω) (π τ) ≤ r ^ t →
        ((Int.toNat (Int.floor t - (N : ℤ)) : ℕ) : ℕ∞) ≤ seqCommonPrefixLen ω τ) ∧
      (∀ (ω τ : ℕ → ι) (t : ℝ),
        ((Int.toNat (Int.floor t + (N : ℤ)) : ℕ) : ℕ∞) ≤ seqCommonPrefixLen ω τ →
        dist (π ω) (π τ) ≤ r ^ t) := by
  obtain ⟨N, h1, h2⟩ := h.exists_ssc_prefix_shift_bound hssc hπ
  refine ⟨N, fun ω τ t hd ↦ coe_le_seqCommonPrefixLen_iff.mpr fun k hk ↦ h1 ω τ t hd k (by omega),
    fun ω τ t hpre ↦ h2 ω τ t fun k hk ↦
      coe_le_seqCommonPrefixLen_iff.mp hpre k (by omega)⟩

end CommonPrefixAndBiLipschitz

/-! ### Section 4: Expanding Branch-Inverse Shift, `FullRel` Coding, and Recurrence Inclusions -/

section ShiftMapAndRecurrence

variable {E ι : Type*}

/-- The **expanding branch-inverse shift map** $T : K \to K$ on a strongly separated homogeneous
self-similar set, defined by conjugating `Dynamics.seqShift` across
`PaperLib.Dynamics.sscCodingHomeomorph`: $T(\pi(\omega)) = \pi(\sigma(\omega))$. -/
noncomputable def sscShiftMap [MetricSpace E] [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ)
    {K : Set E} (hssc : SatisfiesSSC φ K) {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π)
    (x : K) : K :=
  sscCodingHomeomorph h hssc hπ (seqShift ((sscCodingHomeomorph h hssc hπ).symm x))

/-- Definitional unfolding of `PaperLib.Dynamics.sscShiftMap`. -/
lemma sscShiftMap_def [MetricSpace E] [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ) {K : Set E}
    (hssc : SatisfiesSSC φ K) {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) (x : K) :
    sscShiftMap h hssc hπ x =
      sscCodingHomeomorph h hssc hπ (seqShift ((sscCodingHomeomorph h hssc hπ).symm x)) := by rfl

/-- Conjugacy relation $T(\pi(\omega)) = \pi(\sigma(\omega))$ across
`PaperLib.Dynamics.sscCodingHomeomorph`. -/
@[simp, grind =] lemma sscShiftMap_sscCodingHomeomorph [MetricSpace E] [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} (hssc : SatisfiesSSC φ K)
    {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) (ω : ℕ → ι) :
    sscShiftMap h hssc hπ (sscCodingHomeomorph h hssc hπ ω) =
      sscCodingHomeomorph h hssc hπ (seqShift ω) := by
  rw [sscShiftMap_def, Homeomorph.symm_apply_apply]

/-- Continuity of `PaperLib.Dynamics.sscShiftMap`. -/
@[fun_prop]
theorem continuous_sscShiftMap [MetricSpace E] [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ)
    {K : Set E} (hssc : SatisfiesSSC φ K) {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) :
    Continuous (sscShiftMap h hssc hπ) :=
  (sscCodingHomeomorph h hssc hπ).continuous.comp <|
    (continuous_pi fun n ↦ continuous_apply (n + 1)).comp
      (sscCodingHomeomorph h hssc hπ).symm.continuous

/-- Borel measurability of `PaperLib.Dynamics.sscShiftMap`. -/
@[fun_prop]
theorem measurable_sscShiftMap [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} (hssc : SatisfiesSSC φ K)
    {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) : Measurable (sscShiftMap h hssc hπ) :=
  (continuous_sscShiftMap h hssc hπ).measurable

/-- **Branch-inverse property**: if $x \in K$ lies in $\varphi_i(K)$, then $\varphi_i(T(x)) = x$. -/
theorem map_sscShiftMap_of_mem_image [MetricSpace E] [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ)
    {K : Set E} (hssc : SatisfiesSSC φ K) {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π)
    {x : K} {i : ι} (hx : (x : E) ∈ φ i '' K) :
    φ i (sscShiftMap h hssc hπ x : E) = (x : E) := by
  let ω := (sscCodingHomeomorph h hssc hπ).symm x
  have h1 : φ (ω 0) (π (seqShift ω)) = (x : E) := by
    rw [← hπ.map_seqPrepend, seqPrepend_zero_seqShift, codingMap_sscCodingHomeomorph_symm h hssc hπ]
  have hi : ω 0 = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hssc.pairwise_disjoint hne)
      ⟨π (seqShift ω), hπ.mem_attractor _, h1⟩ hx
  rw [sscShiftMap_def, coe_sscCodingHomeomorph_apply, ← hi, h1]

/-- **Branch-inverse uniqueness**: for $x \in K$, $i \in \iota$, and $y \in K$, $\varphi_i(y) = x$
implies $y = T(x)$. -/
theorem eq_sscShiftMap_of_mem_of_map_eq [MetricSpace E] [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ)
    {K : Set E} (hssc : SatisfiesSSC φ K) {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π)
    {x : K} {i : ι} {y : E} (hy : y ∈ K) (hyx : φ i y = (x : E)) :
    y = (sscShiftMap h hssc hπ x : E) :=
  h.injective i <| hyx.trans (map_sscShiftMap_of_mem_image h hssc hπ ⟨y, hy, hyx⟩).symm

/-- Exact iterate conjugacy `sscShiftMap^[n] (sscCodingHomeomorph ω) = sscCodingHomeomorph
(seqShift^[n] ω)` in $K$. -/
@[simp, grind =] theorem iterate_sscShiftMap_sscCodingHomeomorph [MetricSpace E] [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} (hssc : SatisfiesSSC φ K)
    {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) (n : ℕ) (ω : ℕ → ι) :
    (sscShiftMap h hssc hπ)^[n] (sscCodingHomeomorph h hssc hπ ω) =
      sscCodingHomeomorph h hssc hπ (seqShift^[n] ω) :=
  (Function.Semiconj.iterate_right
    (show Function.Semiconj (sscCodingHomeomorph h hssc hπ) seqShift (sscShiftMap h hssc hπ)
      from fun τ ↦ (sscShiftMap_sscCodingHomeomorph h hssc hπ τ).symm) n ω).symm

/-- Coerced iterate conjugacy `(sscShiftMap^[n] (sscCodingHomeomorph ω) : E) = π (seqShift^[n] ω)`.
-/
theorem coe_iterate_sscShiftMap_sscCodingHomeomorph [MetricSpace E] [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} (hssc : SatisfiesSSC φ K)
    {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) (n : ℕ) (ω : ℕ → ι) :
    ((sscShiftMap h hssc hπ)^[n] (sscCodingHomeomorph h hssc hπ ω) : E) = π (seqShift^[n] ω) := by
  rw [iterate_sscShiftMap_sscCodingHomeomorph, coe_sscCodingHomeomorph_apply]

/-- Canonical homeomorphism `OneSidedMarkovSpace (FullRel ι) ≃ₜ (ℕ → ι)` identifying the full
one-sided Markov shift space with the unrestricted sequence space $\mathbb{N} \to \iota$. -/
@[expose] def fullOneSidedHomeomorph (ι : Type*) [TopologicalSpace ι] :
    OneSidedMarkovSpace (FullRel ι) ≃ₜ (ℕ → ι) where
  toFun x := x.1
  invFun ω := ⟨ω, fun _ ↦ trivial⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk fun _ _ ↦ trivial

/-- Definitional unfolding of `PaperLib.Dynamics.fullOneSidedHomeomorph`. -/
lemma fullOneSidedHomeomorph_def (ι : Type*) [TopologicalSpace ι] :
    fullOneSidedHomeomorph ι =
      { toFun := Subtype.val, invFun := fun ω ↦ ⟨ω, fun _ ↦ trivial⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk fun _ _ ↦ trivial } := rfl

/-- Evaluation of `PaperLib.Dynamics.fullOneSidedHomeomorph` on a shift point. -/
@[simp, grind =] lemma fullOneSidedHomeomorph_apply [TopologicalSpace ι]
    (x : OneSidedMarkovSpace (FullRel ι)) : fullOneSidedHomeomorph ι x = x.1 := rfl

/-- Coerced evaluation of `(PaperLib.Dynamics.fullOneSidedHomeomorph ι).symm` on a sequence. -/
@[simp, grind =] lemma coe_fullOneSidedHomeomorph_symm_apply [TopologicalSpace ι] (ω : ℕ → ι) :
    ((fullOneSidedHomeomorph ι).symm ω : ℕ → ι) = ω := rfl

/-- Exact iterate semiconjugacy between `Dynamics.oneSidedMarkovShift (FullRel ι)` and
`Dynamics.seqShift`. -/
@[grind =] theorem fullOneSidedHomeomorph_iterate_oneSidedMarkovShift [TopologicalSpace ι]
    (n : ℕ) (x : OneSidedMarkovSpace (FullRel ι)) :
    fullOneSidedHomeomorph ι ((oneSidedMarkovShift (FullRel ι))^[n] x) =
      seqShift^[n] (fullOneSidedHomeomorph ι x) := by ext k; simp

/-- Topological conjugacy homeomorphism `OneSidedMarkovSpace (FullRel ι) ≃ₜ K` from the full
one-sided Markov shift space onto the strongly separated self-similar attractor $K$. -/
noncomputable def sscMarkovHomeomorph [MetricSpace E] [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ)
    {K : Set E} (hssc : SatisfiesSSC φ K) {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) :
    OneSidedMarkovSpace (FullRel ι) ≃ₜ K :=
  (fullOneSidedHomeomorph ι).trans (sscCodingHomeomorph h hssc hπ)

/-- Definitional unfolding of `PaperLib.Dynamics.sscMarkovHomeomorph`. -/
lemma sscMarkovHomeomorph_def [MetricSpace E] [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E} (h : IsHomogeneousSimilarityIFS r φ)
    {K : Set E} (hssc : SatisfiesSSC φ K) {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) :
    sscMarkovHomeomorph h hssc hπ =
      (fullOneSidedHomeomorph ι).trans (sscCodingHomeomorph h hssc hπ) := by rfl

/-- Coerced evaluation of `PaperLib.Dynamics.sscMarkovHomeomorph` equals $\pi(x_1)$. -/
@[simp, grind =] lemma coe_sscMarkovHomeomorph_apply [MetricSpace E] [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} (hssc : SatisfiesSSC φ K)
    {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) (x : OneSidedMarkovSpace (FullRel ι)) :
    (sscMarkovHomeomorph h hssc hπ x : E) = π x.1 := by rfl

/-- Coerced inverse of `PaperLib.Dynamics.sscMarkovHomeomorph` agrees with
`(PaperLib.Dynamics.sscCodingHomeomorph h hssc hπ).symm`. -/
@[simp, grind =] lemma coe_sscMarkovHomeomorph_symm_apply [MetricSpace E] [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} (hssc : SatisfiesSSC φ K)
    {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) (x : K) :
    ((sscMarkovHomeomorph h hssc hπ).symm x : ℕ → ι) =
      (sscCodingHomeomorph h hssc hπ).symm x := by rfl

/-- Exact iterate conjugacy intertwining `Dynamics.oneSidedMarkovShift (FullRel ι)` and
`PaperLib.Dynamics.sscShiftMap`: $\pi_{\mathrm{M}}(\sigma_{\mathrm{full}}^n(x)) =
T^n(\pi_{\mathrm{M}}(x))$. -/
@[simp, grind =]
theorem sscMarkovHomeomorph_iterate_oneSidedMarkovShift [MetricSpace E] [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} (hssc : SatisfiesSSC φ K)
    {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) (n : ℕ) (x : OneSidedMarkovSpace (FullRel ι)) :
    sscMarkovHomeomorph h hssc hπ ((oneSidedMarkovShift (FullRel ι))^[n] x) =
      (sscShiftMap h hssc hπ)^[n] (sscMarkovHomeomorph h hssc hπ x) := by
  rw [sscMarkovHomeomorph_def, Homeomorph.trans_apply, Homeomorph.trans_apply,
    fullOneSidedHomeomorph_iterate_oneSidedMarkovShift, iterate_sscShiftMap_sscCodingHomeomorph]

/-- **Self-Similar Quantitative Recurrence Set Inclusions**: for any homogeneous similarity IFS
$\varphi$ over a finite discrete alphabet $\iota$ satisfying `Dynamics.SatisfiesSSC` on $K$ with
coding map $\pi$, there exists $N \in \mathbb{N}$ depending only on $(\varphi, K)$ such that for
every rate function $\psi : \mathbb{N} \to \mathbb{R}$,
\[
  \pi\bigl(\{\omega : |\sigma^n \omega \wedge \omega| \ge \max(0, \lfloor \psi(n) \rfloor) + N
    \text{ i.o.}\}\bigr)
  \subseteq \{x \in K : d(T^n x, x) \le r^{\psi(n)} \text{ i.o.}\}
  \subseteq \pi\bigl(\{\omega : |\sigma^n \omega \wedge \omega| \ge
    \max(0, \lfloor \psi(n) \rfloor - N) \text{ i.o.}\}\bigr).
\] -/
theorem IsHomogeneousSimilarityIFS.exists_ssc_recurrence_inclusions [MetricSpace E]
    [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι] {r : ℝ} {φ : ι → E → E}
    (h : IsHomogeneousSimilarityIFS r φ) {K : Set E} (hssc : SatisfiesSSC φ K)
    {π : (ℕ → ι) → E} (hπ : IsCodingMap φ K π) :
    ∃ N : ℕ, ∀ ψ : ℕ → ℝ,
      π '' {ω : ℕ → ι | ∃ᶠ n : ℕ in atTop,
          ((Int.toNat (Int.floor (ψ n)) + N : ℕ) : ℕ∞) ≤
            seqCommonPrefixLen (seqShift^[n] ω) ω} ⊆
        Subtype.val '' {x : K | ∃ᶠ n : ℕ in atTop,
          dist ((sscShiftMap h hssc hπ)^[n] x) x ≤ r ^ (ψ n)} ∧
      Subtype.val '' {x : K | ∃ᶠ n : ℕ in atTop,
          dist ((sscShiftMap h hssc hπ)^[n] x) x ≤ r ^ (ψ n)} ⊆
        π '' {ω : ℕ → ι | ∃ᶠ n : ℕ in atTop,
          ((Int.toNat (Int.floor (ψ n) - (N : ℤ)) : ℕ) : ℕ∞) ≤
            seqCommonPrefixLen (seqShift^[n] ω) ω} := by
  obtain ⟨N, h1, h2⟩ := h.exists_ssc_prefix_shift_bound hssc hπ
  refine ⟨N, fun ψ ↦ ⟨?_, ?_⟩⟩
  · -- Step 1: Forward inclusion from symbolic prefix recurrence to metric recurrence.
    rintro _ ⟨ω, hω, rfl⟩
    refine ⟨sscCodingHomeomorph h hssc hπ ω, hω.mono fun n hn ↦ ?_, rfl⟩
    rw [Subtype.dist_eq, coe_iterate_sscShiftMap_sscCodingHomeomorph, coe_sscCodingHomeomorph_apply]
    refine h2 (seqShift^[n] ω) ω (ψ n) fun k hk ↦ ?_
    have hk_lt : k < Int.toNat (Int.floor (ψ n)) + N := by omega
    exact coe_le_seqCommonPrefixLen_iff.mp hn k hk_lt
  · -- Step 2: Reverse inclusion from metric recurrence to symbolic prefix recurrence.
    rintro _ ⟨x, hx, rfl⟩
    let ω := (sscCodingHomeomorph h hssc hπ).symm x
    have hx_eq : x = sscCodingHomeomorph h hssc hπ ω :=
      ((sscCodingHomeomorph h hssc hπ).apply_symm_apply x).symm
    refine ⟨ω, hx.mono fun n hn ↦ ?_, codingMap_sscCodingHomeomorph_symm h hssc hπ x⟩
    rw [hx_eq, Subtype.dist_eq, coe_iterate_sscShiftMap_sscCodingHomeomorph,
      coe_sscCodingHomeomorph_apply] at hn
    refine coe_le_seqCommonPrefixLen_iff.mpr fun k hk ↦ ?_
    exact h1 (seqShift^[n] ω) ω (ψ n) hn k (by omega)

end ShiftMapAndRecurrence

/-! ### Section 5: Middle-Third Cantor Witness in `EuclideanSpace ℝ (Fin 1)` -/

section CantorEuclideanWitness

/-- The middle-third Cantor similarity IFS on `EuclideanSpace ℝ (Fin 1)`:
$\varphi_0(x) = \frac{1}{3} x$ and $\varphi_1(x) = \frac{1}{3} x + \frac{2}{3} e_0$. -/
@[expose] noncomputable def cantorMap (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  if i = 0 then (1 / 3 : ℝ) • x else (1 / 3 : ℝ) • x + EuclideanSpace.single 0 (2 / 3 : ℝ)

/-- Definitional unfolding of `PaperLib.Dynamics.cantorMap`. -/
lemma cantorMap_def : cantorMap = fun (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) ↦
    if i = 0 then (1 / 3 : ℝ) • x else (1 / 3 : ℝ) • x + EuclideanSpace.single 0 (2 / 3 : ℝ) :=
  rfl

/-- First branch evaluation $\varphi_0(x) = \frac{1}{3} x$ of `PaperLib.Dynamics.cantorMap`. -/
@[simp, grind =] lemma cantorMap_zero (x : EuclideanSpace ℝ (Fin 1)) :
    cantorMap 0 x = (1 / 3 : ℝ) • x := rfl

/-- Second branch evaluation $\varphi_1(x) = \frac{1}{3} x + \frac{2}{3} e_0$ of
`PaperLib.Dynamics.cantorMap`. -/
@[simp, grind =] lemma cantorMap_one (x : EuclideanSpace ℝ (Fin 1)) :
    cantorMap 1 x = (1 / 3 : ℝ) • x + EuclideanSpace.single 0 (2 / 3 : ℝ) := rfl

/-- `PaperLib.Dynamics.cantorMap` is a homogeneous contracting similarity IFS with ratio $1/3$. -/
theorem isHomogeneousSimilarityIFS_cantorMap :
    IsHomogeneousSimilarityIFS (1 / 3 : ℝ) cantorMap := by
  refine ⟨by norm_num, by norm_num, fun i ↦ ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [cantorMap_zero, cantorMap_zero, dist_smul₀, Real.norm_of_nonneg (by positivity)]
  · rw [cantorMap_one, cantorMap_one, dist_add_right, dist_smul₀,
      Real.norm_of_nonneg (by positivity)]

/-- The middle-third Cantor attractor in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def cantorAttractor : Set (EuclideanSpace ℝ (Fin 1)) :=
  (isHomogeneousSimilarityIFS_cantorMap.attractor : Set (EuclideanSpace ℝ (Fin 1)))

/-- Definitional unfolding of `PaperLib.Dynamics.cantorAttractor`. -/
lemma cantorAttractor_def : cantorAttractor =
    (isHomogeneousSimilarityIFS_cantorMap.attractor : Set (EuclideanSpace ℝ (Fin 1))) := by rfl

/-- Every point of `PaperLib.Dynamics.cantorAttractor` has coordinate $x_0 \in [0, 1]$. -/
theorem cantorAttractor_subset_Icc :
    cantorAttractor ⊆ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} := by
  rw [cantorAttractor_def, isHomogeneousSimilarityIFS_cantorMap.attractor_def,
    IsHyperbolicIFSWith.attractor_eq]
  refine attractor_subset_of_mapsTo isHomogeneousSimilarityIFS_cantorMap.isHyperbolicIFS
    (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous) ⟨0, by simp⟩ fun i x hx ↦ ?_
  obtain ⟨hx0, hx1⟩ := hx
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp only [Set.mem_ofPred_eq, cantorMap_zero, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
    constructor <;> linarith
  · simp only [Set.mem_ofPred_eq, cantorMap_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, ↓reduceIte, Set.mem_Icc]
    constructor <;> linarith

/-- `PaperLib.Dynamics.cantorMap` satisfies the Strong Separation Condition on
`PaperLib.Dynamics.cantorAttractor`. -/
theorem satisfiesSSC_cantorMap : SatisfiesSSC cantorMap cantorAttractor := by
  refine ⟨isHomogeneousSimilarityIFS_cantorMap.attractor.isCompact,
    isHomogeneousSimilarityIFS_cantorMap.attractor.nonempty,
    isHomogeneousSimilarityIFS_cantorMap.iUnion_image_attractor, fun i j hij ↦ ?_⟩
  dsimp only; rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain ⟨hx0, hx1⟩ := cantorAttractor_subset_Icc hx
  obtain ⟨hy0, hy1⟩ := cantorAttractor_subset_Icc hy
  have hcoord : cantorMap j y 0 = cantorMap i x 0 := congrArg (fun z ↦ z 0) hxy
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · exact hij rfl
  · simp only [cantorMap_zero, cantorMap_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, ↓reduceIte] at hcoord; linarith
  · simp only [cantorMap_zero, cantorMap_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, ↓reduceIte] at hcoord; linarith
  · exact hij rfl

/-- Positive non-vacuity witness: `EuclideanSpace ℝ (Fin 1)` carries a nontrivial two-branch
homogeneous similarity IFS satisfying `Dynamics.SatisfiesSSC`. -/
theorem exists_nontrivial_isHomogeneousSimilarityIFS_ssc :
    ∃ (E : Type) (_ : MetricSpace E) (_ : Nontrivial E) (r : ℝ)
      (φ : Fin 2 → E → E) (K : Set E), IsHomogeneousSimilarityIFS r φ ∧ SatisfiesSSC φ K :=
  ⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, 1 / 3, cantorMap, cantorAttractor,
    isHomogeneousSimilarityIFS_cantorMap, satisfiesSSC_cantorMap⟩

/-- Negative non-tautology witness: on `EuclideanSpace ℝ (Fin 1)`, the two-branch identity family
fails `PaperLib.Dynamics.IsHomogeneousSimilarityIFS` for every ratio $r \in \mathbb{R}$. -/
theorem exists_nontrivial_not_isHomogeneousSimilarityIFS :
    ∃ (E : Type) (_ : MetricSpace E) (_ : Nontrivial E) (φ : Fin 2 → E → E),
      ∀ r : ℝ, ¬ IsHomogeneousSimilarityIFS r φ := by
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  refine ⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, fun _ x ↦ x, fun r hr ↦ ?_⟩
  have hd := hr.dist_eq 0 v 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : v 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := congrArg (fun z ↦ z 0) h0
    simp [v] at h1
  have hpos : 0 < dist v 0 := dist_pos.mpr hv_ne
  linarith [mul_lt_of_lt_one_left hpos hr.r_lt_one]

end CantorEuclideanWitness

end PaperLib.Dynamics
