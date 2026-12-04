/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.StatisticalMechanics.MultivariateHardCore
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Pairwise Influence and Spectral Independence for Configuration Laws

This module formalizes configuration pinnings, site occupancy and vacancy marginals, unfixed
coordinates, pairwise influence matrices, spectral independence, and $\ell_\infty$-spectral
independence (Anari, Liu, and Oveis Gharan, 2020) for distributions over subset configurations
$\sigma \subseteq V$, together with the bridge to `PaperLib`'s hard-core Gibbs distribution
(`SimpleGraph.mvHardCoreGibbs`) and single-site heat-bath Glauber dynamics
(`SimpleGraph.mvGlauberMatrix`).

## Main declarations

- `PaperLib.ProbabilityTheory.ConfigPinning`: disjoint pair $(S_0, S_1)$ of sites pinned to $0$
  and $1$.
- `PaperLib.ProbabilityTheory.siteOneProb`, `PaperLib.ProbabilityTheory.siteZeroProb`,
  `PaperLib.ProbabilityTheory.unfixedCoords`: site occupancy/vacancy marginals and unfixed
  coordinate set $A_\mu$.
- `PaperLib.ProbabilityTheory.pairwiseInfluence`, `PaperLib.ProbabilityTheory.influenceMatrix`,
  `PaperLib.ProbabilityTheory.lInfInfluenceNorm`: pairwise influence $\Psi_\mu(i, j)$, the
  $|A_\mu| \times |A_\mu|$ influence matrix $\Psi_\mu$, and its $\ell_\infty$ row-sum norm
  $\|\Psi_\mu\|_\infty$.
- `PaperLib.ProbabilityTheory.pinnedDist`, `PaperLib.ProbabilityTheory.IsSpectrallyIndependent`,
  `PaperLib.ProbabilityTheory.IsLInfSpectrallyIndependent`: conditional law $\mu^\tau$ under a valid
  pinning $\tau$, spectral independence, and $\ell_\infty$-spectral independence.
- `PaperLib.ProbabilityTheory.IsLInfSpectrallyIndependent.isSpectrallyIndependent`: proof that
  $\ell_\infty$-spectral independence with constant $C$ implies spectral independence with
  constant $C$.
- `PaperLib.ProbabilityTheory.isLInfSpectrallyIndependent_card`,
  `PaperLib.ProbabilityTheory.isSpectrallyIndependent_card`: universal $|V|$ spectral-independence
  bound for any probability distribution on $2^V$.
- `PaperLib.SimpleGraph.hardCoreConfigDist`, `PaperLib.SimpleGraph.hardCoreStateDist`,
  `PaperLib.SimpleGraph.hardCoreGlauberMatrix`, `PaperLib.SimpleGraph.hardCoreMixingTime`,
  `PaperLib.SimpleGraph.hardCoreCriticalFugacity`: hard-core Gibbs law on `Finset V` and
  `SimpleGraph.IndepSet`, Glauber transition matrix, mixing time, and tree-uniqueness threshold
  $\lambda_c(\Delta) = (\Delta - 1)^{\Delta - 1} / (\Delta - 2)^\Delta$.

## References

- Nima Anari, Kuikui Liu, and Shayan Oveis Gharan, "Spectral independence in high-dimensional
  expanders and applications to the hardcore model", *Proceedings of the 61st Annual IEEE Symposium
  on Foundations of Computer Science (FOCS)*, 2020, 1319–1330.
- Zongchen Chen, Kuikui Liu, and Eric Vigoda, "Optimal mixing of Glauber dynamics: entropy
  factorization via high-dimensional expansion", *Proceedings of the 53rd Annual ACM SIGACT
  Symposium on Theory of Computing (STOC)*, 2021, 1537–1550.
- Dror Weitz, "Counting independent sets up to the tree threshold", *Proceedings of the 38th Annual
  ACM Symposium on Theory of Computing (STOC)*, 2006, 140–149.
-/

public section

noncomputable section

open scoped BigOperators NNReal ENNReal Matrix
open Finset

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section PinningAndInfluence

variable {V : Type*}

/-- A configuration pinning $\tau = (S_0, S_1)$ on $V$, specifying disjoint finite subsets $S_0$ of
sites pinned to $0$ (vacant) and $S_1$ of sites pinned to $1$ (occupied). -/
@[ext]
structure ConfigPinning (V : Type*) where
  /-- Set of sites pinned to $0$ (vacant). -/
  pinnedZero : Finset V
  /-- Set of sites pinned to $1$ (occupied). -/
  pinnedOne : Finset V
  /-- Sites pinned to $0$ and sites pinned to $1$ are disjoint. -/
  disjoint : Disjoint pinnedZero pinnedOne

/-- The empty pinning $(\emptyset, \emptyset)$ constraining no coordinates. -/
@[expose]
def ConfigPinning.empty : ConfigPinning V where
  pinnedZero := ∅
  pinnedOne := ∅
  disjoint := disjoint_empty_left ∅

@[simp]
lemma ConfigPinning.pinnedZero_empty : (ConfigPinning.empty : ConfigPinning V).pinnedZero = ∅ :=
  rfl

@[simp]
lemma ConfigPinning.pinnedOne_empty : (ConfigPinning.empty : ConfigPinning V).pinnedOne = ∅ :=
  rfl

/-- A subset configuration $\sigma \subseteq V$ is compatible with a pinning $\tau = (S_0, S_1)$ if
$S_0 \cap \sigma = \emptyset$ and $S_1 \subseteq \sigma$. -/
def ConfigPinning.Compatible (τ : ConfigPinning V) (s : Finset V) : Prop :=
  Disjoint τ.pinnedZero s ∧ τ.pinnedOne ⊆ s

lemma ConfigPinning.compatible_iff {τ : ConfigPinning V} {s : Finset V} :
    τ.Compatible s ↔ Disjoint τ.pinnedZero s ∧ τ.pinnedOne ⊆ s := by rfl

lemma ConfigPinning.compatible_empty (s : Finset V) :
    (ConfigPinning.empty : ConfigPinning V).Compatible s :=
  ⟨disjoint_empty_left s, empty_subset s⟩

variable [Fintype V]

/-- Site occupancy marginal $p_1(\mu, i) = \sum_{\sigma : i \in \sigma} \mu(\sigma)$. -/
def siteOneProb (μ : Finset V → ℝ) (i : V) : ℝ := by
  classical
  exact ∑ s ∈ univ.filter (fun s : Finset V ↦ i ∈ s), μ s

lemma siteOneProb_def [DecidableEq V] (μ : Finset V → ℝ) (i : V) :
    siteOneProb μ i = ∑ s ∈ univ.filter (fun s : Finset V ↦ i ∈ s), μ s := by
  unfold siteOneProb; congr

/-- Site vacancy marginal $p_0(\mu, i) = \sum_{\sigma : i \notin \sigma} \mu(\sigma)$. -/
def siteZeroProb (μ : Finset V → ℝ) (i : V) : ℝ := by
  classical
  exact ∑ s ∈ univ.filter (fun s : Finset V ↦ i ∉ s), μ s

lemma siteZeroProb_def [DecidableEq V] (μ : Finset V → ℝ) (i : V) :
    siteZeroProb μ i = ∑ s ∈ univ.filter (fun s : Finset V ↦ i ∉ s), μ s := by
  unfold siteZeroProb; congr

/-- The vacancy and occupancy marginals at site $i$ sum to the total mass
$\sum_\sigma \mu(\sigma)$. -/
theorem siteZeroProb_add_siteOneProb (μ : Finset V → ℝ) (i : V) :
    siteZeroProb μ i + siteOneProb μ i = ∑ s : Finset V, μ s := by
  classical
  rw [siteZeroProb_def, siteOneProb_def, add_comm, sum_filter_add_sum_filter_not]

/-- A site $i \in V$ is unfixed under $\mu$ if both $p_0(\mu, i) > 0$ and $p_1(\mu, i) > 0$. -/
def IsUnfixedCoord (μ : Finset V → ℝ) (i : V) : Prop :=
  0 < siteZeroProb μ i ∧ 0 < siteOneProb μ i

lemma isUnfixedCoord_iff {μ : Finset V → ℝ} {i : V} :
    IsUnfixedCoord μ i ↔ 0 < siteZeroProb μ i ∧ 0 < siteOneProb μ i := by rfl

/-- The finite set $A_\mu = \{i \in V : p_0(\mu, i) > 0 \wedge p_1(\mu, i) > 0\}$ of unfixed
coordinates of $\mu$. -/
def unfixedCoords (μ : Finset V → ℝ) : Finset V := by
  classical
  exact univ.filter (IsUnfixedCoord μ)

lemma unfixedCoords_def (μ : Finset V → ℝ) [DecidablePred (IsUnfixedCoord μ)] :
    unfixedCoords μ = univ.filter (IsUnfixedCoord μ) := by
  unfold unfixedCoords; congr

@[simp, grind =]
lemma mem_unfixedCoords_iff {μ : Finset V → ℝ} {i : V} :
    i ∈ unfixedCoords μ ↔ IsUnfixedCoord μ i := by
  classical
  simp [unfixedCoords]

/-- Pairwise influence $\Psi_\mu(i, j) = \Pr_\mu[j \in \sigma \mid i \in \sigma] -
\Pr_\mu[j \in \sigma \mid i \notin \sigma]$ for unfixed coordinates $i, j \in A_\mu$, and $0$ if
either $i \notin A_\mu$ or $j \notin A_\mu$. -/
def pairwiseInfluence (μ : Finset V → ℝ) (i j : V) : ℝ := by
  classical
  exact if IsUnfixedCoord μ i ∧ IsUnfixedCoord μ j then
    (∑ s ∈ univ.filter (fun s : Finset V ↦ i ∈ s ∧ j ∈ s), μ s) / siteOneProb μ i -
      (∑ s ∈ univ.filter (fun s : Finset V ↦ i ∉ s ∧ j ∈ s), μ s) / siteZeroProb μ i
  else 0

lemma pairwiseInfluence_def [DecidableEq V] (μ : Finset V → ℝ) (i j : V)
    [Decidable (IsUnfixedCoord μ i ∧ IsUnfixedCoord μ j)] :
    pairwiseInfluence μ i j =
      if IsUnfixedCoord μ i ∧ IsUnfixedCoord μ j then
        (∑ s ∈ univ.filter (fun s : Finset V ↦ i ∈ s ∧ j ∈ s), μ s) / siteOneProb μ i -
          (∑ s ∈ univ.filter (fun s : Finset V ↦ i ∉ s ∧ j ∈ s), μ s) / siteZeroProb μ i
      else 0 := by
  unfold pairwiseInfluence
  split_ifs
  · congr 2
    · congr 1; ext s; simp
    · congr 1; ext s; simp
  · rfl

/-- The $|A_\mu| \times |A_\mu|$ influence matrix $\Psi_\mu$ restricted to unfixed coordinates. -/
def influenceMatrix (μ : Finset V → ℝ) :
    Matrix (unfixedCoords μ) (unfixedCoords μ) ℝ :=
  fun i j ↦ pairwiseInfluence μ i.1 j.1

@[simp, grind =]
lemma influenceMatrix_apply (μ : Finset V → ℝ) (i j : unfixedCoords μ) :
    influenceMatrix μ i j = pairwiseInfluence μ i.1 j.1 := by rfl

/-- For every unfixed coordinate $i \in A_\mu$, the self-influence is $\Psi_\mu(i, i) = 1$. -/
theorem pairwiseInfluence_self {μ : Finset V → ℝ} {i : V} (hi : IsUnfixedCoord μ i) :
    pairwiseInfluence μ i i = 1 := by
  classical
  rw [pairwiseInfluence_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hi, hi⟩).elim]
  have h1 : univ.filter (fun s : Finset V ↦ i ∈ s ∧ i ∈ s) =
      univ.filter (fun s : Finset V ↦ i ∈ s) := by
    ext s; simp
  have h0 : univ.filter (fun s : Finset V ↦ i ∉ s ∧ i ∈ s) = ∅ := by
    ext s; simp
  rw [h1, h0, sum_empty, zero_div, sub_zero, ← siteOneProb_def, div_self hi.2.ne']

/-- Every diagonal entry of the influence matrix $\Psi_\mu$ equals $1$. -/
theorem influenceMatrix_diag (μ : Finset V → ℝ) (i : unfixedCoords μ) :
    influenceMatrix μ i i = 1 :=
  pairwiseInfluence_self (mem_unfixedCoords_iff.mp i.2)

/-- For a probability distribution $\mu$, every pairwise influence satisfies
$|\Psi_\mu(i, j)| \le 1$. -/
theorem abs_pairwiseInfluence_le_one {μ : Finset V → ℝ} (hμ : IsProbDist μ) (i j : V) :
    |pairwiseInfluence μ i j| ≤ 1 := by
  classical
  rw [pairwiseInfluence_def]
  split_ifs with h
  · rcases h with ⟨⟨h0pos, h1pos⟩, -⟩
    have h1_nonneg : 0 ≤ (∑ s ∈ univ.filter (fun s : Finset V ↦ i ∈ s ∧ j ∈ s), μ s) /
        siteOneProb μ i :=
      div_nonneg (sum_nonneg fun s _ ↦ hμ.nonneg s) h1pos.le
    have h1_le : (∑ s ∈ univ.filter (fun s : Finset V ↦ i ∈ s ∧ j ∈ s), μ s) /
        siteOneProb μ i ≤ 1 := by
      rw [div_le_one h1pos, siteOneProb_def]
      exact sum_le_sum_of_subset_of_nonneg (fun s hs ↦ by
        simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact hs.1) fun s _ _ ↦ hμ.nonneg s
    have h0_nonneg : 0 ≤ (∑ s ∈ univ.filter (fun s : Finset V ↦ i ∉ s ∧ j ∈ s), μ s) /
        siteZeroProb μ i :=
      div_nonneg (sum_nonneg fun s _ ↦ hμ.nonneg s) h0pos.le
    have h0_le : (∑ s ∈ univ.filter (fun s : Finset V ↦ i ∉ s ∧ j ∈ s), μ s) /
        siteZeroProb μ i ≤ 1 := by
      rw [div_le_one h0pos, siteZeroProb_def]
      exact sum_le_sum_of_subset_of_nonneg (fun s hs ↦ by
        simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact hs.1) fun s _ _ ↦ hμ.nonneg s
    rw [abs_le]
    constructor <;> linarith
  · simp

/-- The $\ell_\infty$ influence norm
$\|\Psi_\mu\|_\infty = \max_{i \in A_\mu} \sum_{j \in A_\mu} |\Psi_\mu(i, j)|$ (and $0$ when
$A_\mu = \emptyset$). -/
def lInfInfluenceNorm (μ : Finset V → ℝ) : ℝ :=
  if h : (unfixedCoords μ).Nonempty then
    (unfixedCoords μ).sup' h (fun i ↦ ∑ j ∈ unfixedCoords μ, |pairwiseInfluence μ i j|)
  else 0

lemma lInfInfluenceNorm_def (μ : Finset V → ℝ) :
    lInfInfluenceNorm μ =
      if h : (unfixedCoords μ).Nonempty then
        (unfixedCoords μ).sup' h (fun i ↦ ∑ j ∈ unfixedCoords μ, |pairwiseInfluence μ i j|)
      else 0 := by rfl

/-- The $\ell_\infty$ influence norm is always nonnegative. -/
theorem lInfInfluenceNorm_nonneg (μ : Finset V → ℝ) : 0 ≤ lInfInfluenceNorm μ := by
  rw [lInfInfluenceNorm_def]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (le_sup' (f := fun i ↦ ∑ j ∈ unfixedCoords μ, |pairwiseInfluence μ i j|) hi)
  · exact le_rfl

/-- For every unfixed coordinate $i \in A_\mu$, the absolute influence row sum is bounded by
$\|\Psi_\mu\|_\infty$. -/
theorem sum_abs_pairwiseInfluence_le_lInfInfluenceNorm (μ : Finset V → ℝ) {i : V}
    (hi : i ∈ unfixedCoords μ) :
    ∑ j ∈ unfixedCoords μ, |pairwiseInfluence μ i j| ≤ lInfInfluenceNorm μ := by
  rw [lInfInfluenceNorm_def]
  split_ifs with h
  · exact le_sup' (f := fun k ↦ ∑ j ∈ unfixedCoords μ, |pairwiseInfluence μ k j|) hi
  · exact (h ⟨i, hi⟩).elim

/-- For $C \ge 0$, $\|\Psi_\mu\|_\infty \le C$ if and only if every row sum over $A_\mu$ is at
most $C$. -/
theorem lInfInfluenceNorm_le_iff {μ : Finset V → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    lInfInfluenceNorm μ ≤ C ↔
      ∀ i ∈ unfixedCoords μ, ∑ j ∈ unfixedCoords μ, |pairwiseInfluence μ i j| ≤ C := by
  rw [lInfInfluenceNorm_def]
  split_ifs with h
  · exact sup'_le_iff h (fun i ↦ ∑ j ∈ unfixedCoords μ, |pairwiseInfluence μ i j|)
  · simp only [not_nonempty_iff_eq_empty.mp h, notMem_empty, IsEmpty.forall_iff, implies_true, hC]

/-- Universal cardinality bound $\|\Psi_\mu\|_\infty \le |V|$ for any probability distribution
$\mu$ on $2^V$. -/
theorem lInfInfluenceNorm_le_card {μ : Finset V → ℝ} (hμ : IsProbDist μ) :
    lInfInfluenceNorm μ ≤ (Fintype.card V : ℝ) := by
  rw [lInfInfluenceNorm_le_iff (Nat.cast_nonneg _)]
  intro i _
  calc ∑ j ∈ unfixedCoords μ, |pairwiseInfluence μ i j|
      ≤ ∑ _j ∈ unfixedCoords μ, (1 : ℝ) :=
        sum_le_sum fun j _ ↦ abs_pairwiseInfluence_le_one hμ i j
    _ = ((unfixedCoords μ).card : ℝ) := by simp
    _ ≤ (Fintype.card V : ℝ) := by exact_mod_cast card_le_univ (unfixedCoords μ)

/-- Probability mass $\Pr_\mu[\tau] = \sum_{\sigma \text{ compatible with } \tau} \mu(\sigma)$ of
a configuration pinning $\tau$. -/
def pinningProb (μ : Finset V → ℝ) (τ : ConfigPinning V) : ℝ := by
  classical
  exact ∑ s ∈ univ.filter (τ.Compatible), μ s

lemma pinningProb_def (μ : Finset V → ℝ) (τ : ConfigPinning V)
    [DecidablePred τ.Compatible] :
    pinningProb μ τ = ∑ s ∈ univ.filter (τ.Compatible), μ s := by
  unfold pinningProb; congr

@[simp]
lemma pinningProb_empty (μ : Finset V → ℝ) :
    pinningProb μ (ConfigPinning.empty : ConfigPinning V) = ∑ s : Finset V, μ s := by
  classical
  rw [pinningProb_def, filter_true_of_mem fun s _ ↦ ConfigPinning.compatible_empty s]

/-- The empty pinning has positive probability mass $1$ under every probability distribution
$\mu$. -/
theorem pinningProb_empty_pos {μ : Finset V → ℝ} (hμ : IsProbDist μ) :
    0 < pinningProb μ (ConfigPinning.empty : ConfigPinning V) := by
  rw [pinningProb_empty, hμ.sum_eq_one]
  exact zero_lt_one

/-- The conditional distribution $\mu^\tau$ on $2^V$ given a configuration pinning $\tau$. -/
def pinnedDist (μ : Finset V → ℝ) (τ : ConfigPinning V) (s : Finset V) : ℝ := by
  classical
  exact if τ.Compatible s then μ s / pinningProb μ τ else 0

lemma pinnedDist_apply (μ : Finset V → ℝ) (τ : ConfigPinning V) (s : Finset V)
    [Decidable (τ.Compatible s)] :
    pinnedDist μ τ s = if τ.Compatible s then μ s / pinningProb μ τ else 0 := by
  unfold pinnedDist; split_ifs <;> rfl

theorem pinnedDist_empty {μ : Finset V → ℝ} (hμ : IsProbDist μ) :
    pinnedDist μ (ConfigPinning.empty : ConfigPinning V) = μ := by
  ext s
  classical
  rw [pinnedDist_apply, ite_eq_left_iff.mpr fun h ↦ (h (ConfigPinning.compatible_empty s)).elim,
    pinningProb_empty, hμ.sum_eq_one, div_one]

/-- Conditioning a probability distribution $\mu$ on a pinning $\tau$ with positive probability
mass yields a probability distribution $\mu^\tau$. -/
theorem isProbDist_pinnedDist {μ : Finset V → ℝ} (hμ : IsProbDist μ) {τ : ConfigPinning V}
    (hτ : 0 < pinningProb μ τ) : IsProbDist (pinnedDist μ τ) := by
  classical
  rw [isProbDist_iff]
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [pinnedDist_apply]
    split_ifs
    · exact div_nonneg (hμ.nonneg s) hτ.le
    · exact le_rfl
  · simp_rw [pinnedDist_apply]
    rw [← sum_filter, ← sum_div, ← pinningProb_def, div_self hτ.ne']

/-- A distribution $\mu$ on $2^V$ satisfies spectral independence with constant $C$ if $C \ge 0$
and for every pinning $\tau$ with $\Pr_\mu[\tau] > 0$, all real eigenvalues of $\Psi_{\mu^\tau}$
are at most $C$. -/
def IsSpectrallyIndependent [DecidableEq V] (μ : Finset V → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ τ : ConfigPinning V, 0 < pinningProb μ τ →
    ∀ r ∈ spectrum ℝ (influenceMatrix (pinnedDist μ τ)), r ≤ C

lemma isSpectrallyIndependent_iff [DecidableEq V] {μ : Finset V → ℝ} {C : ℝ} :
    IsSpectrallyIndependent μ C ↔
      0 ≤ C ∧ ∀ τ : ConfigPinning V, 0 < pinningProb μ τ →
        ∀ r ∈ spectrum ℝ (influenceMatrix (pinnedDist μ τ)), r ≤ C := by rfl

/-- A distribution $\mu$ on $2^V$ satisfies $\ell_\infty$-spectral independence with constant $C$ if
$C \ge 0$ and for every pinning $\tau$ with $\Pr_\mu[\tau] > 0$,
$\|\Psi_{\mu^\tau}\|_\infty \le C$. -/
def IsLInfSpectrallyIndependent (μ : Finset V → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ τ : ConfigPinning V, 0 < pinningProb μ τ →
    lInfInfluenceNorm (pinnedDist μ τ) ≤ C

lemma isLInfSpectrallyIndependent_iff {μ : Finset V → ℝ} {C : ℝ} :
    IsLInfSpectrallyIndependent μ C ↔
      0 ≤ C ∧ ∀ τ : ConfigPinning V, 0 < pinningProb μ τ →
        lInfInfluenceNorm (pinnedDist μ τ) ≤ C := by rfl

/-- Monotonicity of $\ell_\infty$-spectral independence in the constant $C$. -/
theorem IsLInfSpectrallyIndependent.mono {μ : Finset V → ℝ} {C₁ C₂ : ℝ}
    (h : IsLInfSpectrallyIndependent μ C₁) (hC : C₁ ≤ C₂) :
    IsLInfSpectrallyIndependent μ C₂ :=
  ⟨h.1.trans hC, fun τ hτ ↦ (h.2 τ hτ).trans hC⟩

/-- Monotonicity of spectral independence in the constant $C$. -/
theorem IsSpectrallyIndependent.mono [DecidableEq V] {μ : Finset V → ℝ} {C₁ C₂ : ℝ}
    (h : IsSpectrallyIndependent μ C₁) (hC : C₁ ≤ C₂) :
    IsSpectrallyIndependent μ C₂ :=
  ⟨h.1.trans hC, fun τ hτ r hr ↦ (h.2 τ hτ r hr).trans hC⟩

/-- Any real eigenvalue of a finite matrix is bounded in absolute value by its maximum absolute row
sum. -/
private lemma real_eigenvalue_le_row_sum {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) {C : ℝ} (hrow : ∀ i : I, ∑ j : I, |M i j| ≤ C)
    {r : ℝ} (hr : r ∈ spectrum ℝ M) : r ≤ C := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hr
  obtain ⟨v, hv_ne, hv_eq⟩ := hr
  have hI : (univ : Finset I).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, univ_eq_empty_iff] at hemp
    exact hv_ne (Subsingleton.elim _ _)
  obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_sup' hI (fun i : I ↦ |v i|)
  have hvi₀_pos : 0 < |v i₀| := by
    by_contra hle
    apply hv_ne
    ext j
    have hj : |v j| ≤ |v i₀| := hi₀ ▸ le_sup' (f := fun i : I ↦ |v i|) (mem_univ j)
    exact abs_nonpos_iff.mp (hj.trans (not_lt.mp hle))
  have hmul : (M *ᵥ v) i₀ = r * v i₀ := by
    have h0 := congrFun hv_eq i₀
    simp only [Matrix.sub_mulVec, Matrix.algebraMap_eq_diagonal, Pi.sub_apply, Pi.zero_apply,
      Matrix.mulVec_diagonal, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      sub_eq_zero] at h0
    exact h0.symm
  have hbound : |r| * |v i₀| ≤ C * |v i₀| := by
    calc |r| * |v i₀| = |r * v i₀| := (abs_mul r (v i₀)).symm
      _ = |(M *ᵥ v) i₀| := by rw [hmul]
      _ = |∑ j : I, M i₀ j * v j| := rfl
      _ ≤ ∑ j : I, |M i₀ j * v j| := abs_sum_le_sum_abs _ _
      _ = ∑ j : I, |M i₀ j| * |v j| := sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ j : I, |M i₀ j| * |v i₀| := sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hi₀ ▸ le_sup' (f := fun i : I ↦ |v i|) (mem_univ j))
            (abs_nonneg _)
      _ = (∑ j : I, |M i₀ j|) * |v i₀| := (sum_mul ..).symm
      _ ≤ C * |v i₀| := mul_le_mul_of_nonneg_right (hrow i₀) hvi₀_pos.le
  exact (le_abs_self r).trans (le_of_mul_le_mul_right hbound hvi₀_pos)

/-- $\ell_\infty$-spectral independence with constant $C$ implies spectral independence with the
same constant $C$. -/
theorem IsLInfSpectrallyIndependent.isSpectrallyIndependent [DecidableEq V]
    {μ : Finset V → ℝ} {C : ℝ} (h : IsLInfSpectrallyIndependent μ C) :
    IsSpectrallyIndependent μ C := by
  refine ⟨h.1, fun τ hτ r hr ↦ ?_⟩
  have hnorm := (lInfInfluenceNorm_le_iff h.1).mp (h.2 τ hτ)
  refine real_eigenvalue_le_row_sum (influenceMatrix (pinnedDist μ τ)) (fun i ↦ ?_) hr
  have hsum : (∑ j : unfixedCoords (pinnedDist μ τ),
      |influenceMatrix (pinnedDist μ τ) i j|) =
      ∑ j ∈ unfixedCoords (pinnedDist μ τ), |pairwiseInfluence (pinnedDist μ τ) i.1 j| := by
    simpa [influenceMatrix_apply] using
      (sum_attach (unfixedCoords (pinnedDist μ τ))
        (fun j ↦ |pairwiseInfluence (pinnedDist μ τ) i.1 j|))
  rw [hsum]
  exact hnorm i.1 i.2

/-- Every probability distribution $\mu$ on $2^V$ satisfies $\ell_\infty$-spectral independence
with constant $|V|$. -/
theorem isLInfSpectrallyIndependent_card {μ : Finset V → ℝ} (hμ : IsProbDist μ) :
    IsLInfSpectrallyIndependent μ (Fintype.card V : ℝ) :=
  ⟨Nat.cast_nonneg _, fun _ hτ ↦ lInfInfluenceNorm_le_card (isProbDist_pinnedDist hμ hτ)⟩

/-- Every probability distribution $\mu$ on $2^V$ satisfies spectral independence with constant
$|V|$. -/
theorem isSpectrallyIndependent_card [DecidableEq V] {μ : Finset V → ℝ} (hμ : IsProbDist μ) :
    IsSpectrallyIndependent μ (Fintype.card V : ℝ) :=
  (isLInfSpectrallyIndependent_card hμ).isSpectrallyIndependent

example : IsSpectrallyIndependent (fun s : Finset (Fin 1) ↦ if s = ∅ then (1 / 2 : ℝ) else 1 / 2)
    (1 : ℝ) := by
  have hprob : IsProbDist (fun s : Finset (Fin 1) ↦ if s = ∅ then (1 / 2 : ℝ) else 1 / 2) := by
    rw [isProbDist_iff]
    refine ⟨fun s ↦ by split_ifs <;> norm_num, ?_⟩
    have hcard : (univ : Finset (Finset (Fin 1))).card = 2 := by simp
    have hsum : ∑ s : Finset (Fin 1), (if s = ∅ then (1 / 2 : ℝ) else 1 / 2) =
        ∑ _s : Finset (Fin 1), (1 / 2 : ℝ) :=
      sum_congr rfl fun s _ ↦ by split_ifs <;> rfl
    rw [hsum, sum_const, hcard]
    norm_num
  simpa using isSpectrallyIndependent_card hprob

end PinningAndInfluence

end PaperLib.ProbabilityTheory

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.ProbabilityTheory PaperLib.ProbabilityTheory

section HardCoreBridge

variable {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-- The hard-core Gibbs distribution $\mu_{G,\lambda}$ viewed as a real-valued probability
distribution on `Finset V`, supported on the independent sets of $G$. -/
def hardCoreConfigDist (a : ℝ≥0) (s : Finset V) : ℝ := by
  classical
  exact if G.IsIndepSet (s : Set V) then
    ((a : ℝ) ^ s.card) / (G.mvHardCorePartition (fun _ ↦ a) : ℝ)
  else 0

lemma hardCoreConfigDist_apply (a : ℝ≥0) (s : Finset V)
    [Decidable (G.IsIndepSet (s : Set V))] :
    hardCoreConfigDist G a s =
      if G.IsIndepSet (s : Set V) then
        ((a : ℝ) ^ s.card) / (G.mvHardCorePartition (fun _ ↦ a) : ℝ)
      else 0 := by
  unfold hardCoreConfigDist; split_ifs <;> rfl

/-- The hard-core configuration distribution `hardCoreConfigDist G a` is a valid probability
distribution on `Finset V`. -/
theorem isProbDist_hardCoreConfigDist (a : ℝ≥0) :
    IsProbDist (hardCoreConfigDist G a) := by
  classical
  rw [isProbDist_iff]
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [hardCoreConfigDist_apply]
    split_ifs
    · exact div_nonneg (pow_nonneg a.coe_nonneg _) (NNReal.coe_nonneg _)
    · exact le_rfl
  · simp_rw [hardCoreConfigDist_apply]
    rw [← sum_filter, ← sum_div]
    have hpart : (G.mvHardCorePartition (fun _ ↦ a) : ℝ) =
        ∑ s ∈ univ.filter (fun s : Finset V ↦ G.IsIndepSet (s : Set V)), (a : ℝ) ^ s.card := by
      rw [mvHardCorePartition_def, NNReal.coe_sum]
      symm
      refine sum_bij (fun s hs ↦ ⟨s, (mem_filter.mp hs).2⟩) (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun I _ ↦ ⟨I.val, mem_filter.mpr ⟨mem_univ _, I.property⟩, rfl⟩)
        (fun _ _ ↦ by simp)
    have hpos : (0 : ℝ) < (G.mvHardCorePartition (fun _ ↦ a) : ℝ) := by
      exact_mod_cast G.mvHardCorePartition_pos (fun _ ↦ a)
    rw [← hpart, div_self hpos.ne']

/-- The stationary hard-core probability distribution on the state space
`SimpleGraph.IndepSet G`. -/
def hardCoreStateDist (a : ℝ≥0) (I : _root_.SimpleGraph.IndepSet G) : ℝ :=
  G.mvHardCoreGibbs (fun _ ↦ a) I

lemma hardCoreStateDist_apply (a : ℝ≥0) (I : _root_.SimpleGraph.IndepSet G) :
    hardCoreStateDist G a I = G.mvHardCoreGibbs (fun _ ↦ a) I := by rfl

/-- On any independent set $I$, the subset distribution `hardCoreConfigDist` agrees with
`hardCoreStateDist`. -/
theorem hardCoreConfigDist_val_eq_hardCoreStateDist (a : ℝ≥0)
    (I : _root_.SimpleGraph.IndepSet G) :
    hardCoreConfigDist G a I.val = hardCoreStateDist G a I := by
  classical
  rw [hardCoreConfigDist_apply, ite_eq_left I.property, hardCoreStateDist_apply,
    mvHardCoreGibbs_apply, mvHardCoreWeight_const]
  rfl

/-- `hardCoreStateDist G a` is a probability distribution on `SimpleGraph.IndepSet G`. -/
theorem isProbDist_hardCoreStateDist (a : ℝ≥0) :
    IsProbDist (hardCoreStateDist G a) :=
  _root_.SimpleGraph.isProbDist_mvHardCoreGibbs G (fun _ ↦ a)

/-- The real transition matrix $P_{\mathrm{GD}}$ of the single-site heat-bath hard-core Glauber
dynamics on `SimpleGraph.IndepSet G` at fugacity `a`. -/
def hardCoreGlauberMatrix (a : ℝ≥0) :
    Matrix (_root_.SimpleGraph.IndepSet G) (_root_.SimpleGraph.IndepSet G) ℝ :=
  G.mvGlauberMatrix (fun _ ↦ a)

lemma hardCoreGlauberMatrix_apply (a : ℝ≥0) (I J : _root_.SimpleGraph.IndepSet G) :
    hardCoreGlauberMatrix G a I J = G.mvGlauberMatrix (fun _ ↦ a) I J := by rfl

/-- The total-variation mixing time $T_{\mathrm{mix}}(P_{\mathrm{GD}})$ (with threshold $1/4$) of
the hard-core Glauber dynamics on $G$ at fugacity `a`. -/
def hardCoreMixingTime (a : ℝ≥0) : ℕ :=
  (hardCoreGlauberMatrix G a).mixingTime (hardCoreStateDist G a) (1 / 4)

lemma hardCoreMixingTime_def (a : ℝ≥0) :
    hardCoreMixingTime G a =
      (hardCoreGlauberMatrix G a).mixingTime (hardCoreStateDist G a) (1 / 4) := by rfl

end HardCoreBridge

section CriticalThreshold

/-- The tree-uniqueness critical fugacity
$\lambda_c(\Delta) = \frac{(\Delta - 1)^{\Delta - 1}}{(\Delta - 2)^\Delta}$ for maximum degree
$\Delta$. -/
def hardCoreCriticalFugacity (Δ : ℕ) : ℝ :=
  ((Δ - 1 : ℕ) : ℝ) ^ (Δ - 1) / ((Δ - 2 : ℕ) : ℝ) ^ Δ

lemma hardCoreCriticalFugacity_def (Δ : ℕ) :
    hardCoreCriticalFugacity Δ =
      ((Δ - 1 : ℕ) : ℝ) ^ (Δ - 1) / ((Δ - 2 : ℕ) : ℝ) ^ Δ := by rfl

/-- For $\Delta \ge 2$, `hardCoreCriticalFugacity Δ` agrees with
`SimpleGraph.hardCoreTreeThresholdReal Δ`. -/
theorem hardCoreCriticalFugacity_eq_hardCoreTreeThresholdReal {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    hardCoreCriticalFugacity Δ = _root_.SimpleGraph.hardCoreTreeThresholdReal Δ := by
  rw [hardCoreCriticalFugacity_def, _root_.SimpleGraph.hardCoreTreeThresholdReal_def]
  have h1 : ((Δ - 1 : ℕ) : ℝ) = (Δ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
  have h2 : ((Δ - 2 : ℕ) : ℝ) = (Δ : ℝ) - 2 := by
    rw [Nat.cast_sub hΔ, Nat.cast_ofNat]
  rw [h1, h2]

/-- For $\Delta \ge 3$, the critical fugacity $\lambda_c(\Delta)$ is strictly positive. -/
theorem hardCoreCriticalFugacity_pos {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    0 < hardCoreCriticalFugacity Δ := by
  rw [hardCoreCriticalFugacity_def]
  have h1 : 0 < ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Δ - 1)
  have h2 : 0 < ((Δ - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Δ - 2)
  positivity

/-- The critical fugacity $\lambda_c(\Delta)$ is nonnegative for every $\Delta : \mathbb{N}$. -/
theorem hardCoreCriticalFugacity_nonneg (Δ : ℕ) :
    0 ≤ hardCoreCriticalFugacity Δ := by
  rw [hardCoreCriticalFugacity_def]
  positivity

/-- The critical fugacity $\lambda_c(\Delta)$ as a nonnegative real number `ℝ≥0`. -/
@[expose]
def hardCoreCriticalFugacityNNReal (Δ : ℕ) : ℝ≥0 :=
  ⟨hardCoreCriticalFugacity Δ, hardCoreCriticalFugacity_nonneg Δ⟩

@[simp, grind =]
lemma coe_hardCoreCriticalFugacityNNReal (Δ : ℕ) :
    (hardCoreCriticalFugacityNNReal Δ : ℝ) = hardCoreCriticalFugacity Δ := by rfl

example : hardCoreCriticalFugacity 3 = 4 := by
  rw [hardCoreCriticalFugacity_eq_hardCoreTreeThresholdReal (by omega)]
  exact hardCoreTreeThresholdReal_three

end CriticalThreshold

end PaperLib.SimpleGraph
