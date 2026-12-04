module

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import PaperLib.Probability.Exchangeability.Partition
public import PaperLib.Probability.Exchangeability.Randomization

import Mathlib.Probability.StrongLaw

/-!
# Kingman's Paint-Box Partitions and Strong Law for Asymptotic Block Frequencies

This module develops Kingman's paint-box intervals and random partitions constructed from
sub-probability weight sequences $p \in \mathcal{A}$, establishes Etemadi's strong law of large
numbers for latent vertex sets, dust complements, and tail unions, and proves the deterministic and
almost-sure decreasing rearrangement theorems identifying the ordered block asymptotic densities of
latent block and paint-box partitions with `TauCeti.decreasingRearrangement` $p$.

## Main declarations

- `ProbabilityTheory.paintboxCumSum`, `ProbabilityTheory.paintboxInterval`,
  `ProbabilityTheory.paintboxSetoid`, `ProbabilityTheory.paintboxPartition`: cumulative endpoints
  $s_n(p) = \sum_{k=0}^{n-1} p_k$, half-open intervals $I_i(p) = [s_i(p), s_{i+1}(p))$, and
  Kingman's paint-box partitions $\Pi_p(u)$ and $\Pi_{p, U}(\omega)$.
- `ProbabilityTheory.isExchangeablePartition_paintboxPartition`,
  `ProbabilityTheory.IsExchangeable.isExchangeablePartition_paintboxPartition`,
  `ProbabilityTheory.isExchangeablePartition_paintboxPartition_infinitePi`: exchangeability of
  Kingman's paint-box partitions driven by finitarily invariant, exchangeable, and i.i.d. infinite
  product sequences.
- `ProbabilityTheory.latentVertexSet`,
  `ProbabilityTheory.ae_hasAsymptoticDensity_latentVertexSet`,
  `ProbabilityTheory.ae_forall_hasAsymptoticDensity_latentVertexSet`,
  `ProbabilityTheory.ae_hasAsymptoticDensity_latentVertexSet_compl_iUnion`,
  `ProbabilityTheory.ae_forall_hasAsymptoticDensity_biUnion_latentVertexSet_gt_tsum`: strong law of
  large numbers for latent vertex sets $V_S(X, \omega)$, dust complements, and tail unions.
- `ProbabilityTheory.blockAsymptoticDensity`, `ProbabilityTheory.latentBlockLeaderIndex`,
  `ProbabilityTheory.isSubProbWeightSeq_blockAsymptoticDensity`,
  `ProbabilityTheory.hasAsymptoticDensity_orderedBlock_latentBlockSetoid`,
  `ProbabilityTheory.decreasingRearrangement_blockAsymptoticDensity_latentBlockSetoid`:
  sub-probability weight property and decreasing rearrangement identity for ordered block
  asymptotic densities.
- `ProbabilityTheory.ae_decreasingRearrangement_blockAsymptoticDensity_latentBlockSetoid`,
  `ProbabilityTheory.ae_decreasingRearrangement_blockAsymptoticDensity_paintboxPartition`,
  `ProbabilityTheory.ae_decreasingRearrangement_paintboxPartition_eq_self`,
  `ProbabilityTheory.ae_decreasingRearrangement_paintboxPartition_of_uniform_Ico`: almost-sure
  identification of rearranged ordered block asymptotic densities with $p^\downarrow$ and (for
  $p \in \mathcal{A}^\downarrow$) with $p$.
-/

@[expose] public section

section PaintboxConstruction

open Function MeasureTheory

namespace ProbabilityTheory

/-- Partial sum $s_n(p) = \sum_{k=0}^{n-1} p_k$ of a weight sequence
$p : \mathbb{N} \to \mathbb{R}$, providing the endpoints of Kingman's paint-box intervals. -/
def paintboxCumSum (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, p k

/-- Unfolding formula for `ProbabilityTheory.paintboxCumSum`. -/
lemma paintboxCumSum_def (p : ℕ → ℝ) (n : ℕ) :
    paintboxCumSum p n = ∑ k ∈ Finset.range n, p k :=
  rfl

/-- The $0$-th paint-box cumulative sum $s_0(p)$ equals $0$. -/
@[simp, grind =]
lemma paintboxCumSum_zero (p : ℕ → ℝ) : paintboxCumSum p 0 = 0 := by
  simp [paintboxCumSum]

/-- Successor recurrence $s_{n+1}(p) = s_n(p) + p_n$ for `ProbabilityTheory.paintboxCumSum`. -/
lemma paintboxCumSum_succ (p : ℕ → ℝ) (n : ℕ) :
    paintboxCumSum p (n + 1) = paintboxCumSum p n + p n :=
  Finset.sum_range_succ p n

/-- For $p \in \mathcal{A}$, the cumulative sum $n \mapsto s_n(p)$ is monotone. -/
theorem paintboxCumSum_mono {p : ℕ → ℝ} (hp : IsSubProbWeightSeq p) :
    Monotone (paintboxCumSum p) :=
  fun _ _ hab ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    fun k _ _ ↦ hp.nonneg k

/-- For $p \in \mathcal{A}$, $0 \le s_n(p)$ for all $n \in \mathbb{N}$. -/
theorem paintboxCumSum_nonneg {p : ℕ → ℝ} (hp : IsSubProbWeightSeq p) (n : ℕ) :
    0 ≤ paintboxCumSum p n :=
  Finset.sum_nonneg fun k _ ↦ hp.nonneg k

/-- For $p \in \mathcal{A}$, $s_n(p) \le 1$ for all $n \in \mathbb{N}$. -/
theorem paintboxCumSum_le_one {p : ℕ → ℝ} (hp : IsSubProbWeightSeq p) (n : ℕ) :
    paintboxCumSum p n ≤ 1 :=
  (hp.summable.sum_le_tsum (Finset.range n) fun k _ ↦ hp.nonneg k).trans hp.tsum_le_one

/-- The $i$-th **paint-box interval** $I_i(p) = [s_i(p), s_{i+1}(p)) \subseteq \mathbb{R}$ of a
weight sequence $p : \mathbb{N} \to \mathbb{R}$. -/
def paintboxInterval (p : ℕ → ℝ) (i : ℕ) : Set ℝ :=
  Set.Ico (paintboxCumSum p i) (paintboxCumSum p (i + 1))

/-- Unfolding formula for `ProbabilityTheory.paintboxInterval`. -/
lemma paintboxInterval_def (p : ℕ → ℝ) (i : ℕ) :
    paintboxInterval p i = Set.Ico (paintboxCumSum p i) (paintboxCumSum p (i + 1)) :=
  rfl

/-- Membership characterization for the paint-box interval $I_i(p) = [s_i(p), s_{i+1}(p))$. -/
@[simp, grind =]
lemma mem_paintboxInterval_iff {p : ℕ → ℝ} {i : ℕ} {x : ℝ} :
    x ∈ paintboxInterval p i ↔ paintboxCumSum p i ≤ x ∧ x < paintboxCumSum p (i + 1) :=
  Iff.rfl

/-- For $p \in \mathcal{A}$, every paint-box interval $I_i(p)$ is contained in $[0, 1)$. -/
theorem paintboxInterval_subset_Ico {p : ℕ → ℝ} (hp : IsSubProbWeightSeq p) (i : ℕ) :
    paintboxInterval p i ⊆ Set.Ico 0 1 :=
  fun _ hx ↦ ⟨(paintboxCumSum_nonneg hp i).trans hx.1,
    hx.2.trans_le (paintboxCumSum_le_one hp (i + 1))⟩

/-- For $p \in \mathcal{A}$, every paint-box interval $I_i(p)$ is contained in $[0, 1]$. -/
theorem paintboxInterval_subset_Icc {p : ℕ → ℝ} (hp : IsSubProbWeightSeq p) (i : ℕ) :
    paintboxInterval p i ⊆ Set.Icc 0 1 :=
  (paintboxInterval_subset_Ico hp i).trans Set.Ico_subset_Icc_self

/-- For $p \in \mathcal{A}$, the paint-box intervals $(I_i(p))_{i \in \mathbb{N}}$ are pairwise
disjoint. -/
theorem pairwise_disjoint_paintboxInterval {p : ℕ → ℝ} (hp : IsSubProbWeightSeq p) :
    Pairwise (Disjoint on paintboxInterval p) := by
  have hmono : Monotone (paintboxCumSum p) := paintboxCumSum_mono hp
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    have hle : paintboxCumSum p (i + 1) ≤ paintboxCumSum p j := hmono hlt
    linarith [hxi.2, hxj.1]
  · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    have hle : paintboxCumSum p (j + 1) ≤ paintboxCumSum p i := hmono hgt
    linarith [hxi.1, hxj.2]

/-- Every paint-box interval $I_i(p)$ is Borel measurable in $\mathbb{R}$. -/
theorem measurableSet_paintboxInterval (p : ℕ → ℝ) (i : ℕ) :
    MeasurableSet (paintboxInterval p i) :=
  measurableSet_Ico

/-- The Lebesgue measure of $I_i(p)$ equals `ENNReal.ofReal (p i)`. -/
theorem volume_paintboxInterval (p : ℕ → ℝ) (i : ℕ) :
    volume (paintboxInterval p i) = ENNReal.ofReal (p i) := by
  simp [paintboxInterval, Real.volume_Ico, paintboxCumSum_succ]

/-- **Kingman's paint-box partition** $\Pi_p(u) = \Pi_{I(p)}(u)$ associated with a weight sequence
$p : \mathbb{N} \to \mathbb{R}$ and a sample sequence $u : \mathbb{N} \to \mathbb{R}$. -/
def paintboxSetoid (p : ℕ → ℝ) (u : ℕ → ℝ) : Setoid ℕ :=
  latentBlockSetoid (paintboxInterval p) u

/-- Unfolding formula for `ProbabilityTheory.paintboxSetoid` as a function of the sample
sequence. -/
lemma paintboxSetoid_def (p : ℕ → ℝ) :
    paintboxSetoid p = latentBlockSetoid (paintboxInterval p) :=
  rfl

/-- Pointwise identification of `ProbabilityTheory.paintboxSetoid` with
`ProbabilityTheory.latentBlockSetoid` on `ProbabilityTheory.paintboxInterval`. -/
@[simp, grind =]
lemma paintboxSetoid_eq_latentBlockSetoid (p : ℕ → ℝ) (u : ℕ → ℝ) :
    paintboxSetoid p u = latentBlockSetoid (paintboxInterval p) u :=
  rfl

/-- **Kingman's paint-box random partition** $\Pi_{p, U}(\omega) = \Pi_p(j \mapsto U_j(\omega))$
driven by a real sequence $p : \mathbb{N} \to \mathbb{R}$ and a sequence of real random variables
$U : \mathbb{N} \to \Omega \to \mathbb{R}$. -/
def paintboxPartition {Ω : Type*} (p : ℕ → ℝ) (U : ℕ → Ω → ℝ) (ω : Ω) : Setoid ℕ :=
  paintboxSetoid p (fun j ↦ U j ω)

/-- Unfolding formula for `ProbabilityTheory.paintboxPartition`. -/
lemma paintboxPartition_def {Ω : Type*} (p : ℕ → ℝ) (U : ℕ → Ω → ℝ) :
    paintboxPartition p U = fun ω ↦ paintboxSetoid p (fun j ↦ U j ω) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.paintboxPartition` at a sample point
$\omega \in \Omega$. -/
@[simp, grind =]
lemma paintboxPartition_apply {Ω : Type*} (p : ℕ → ℝ) (U : ℕ → Ω → ℝ) (ω : Ω) :
    paintboxPartition p U ω = paintboxSetoid p (fun j ↦ U j ω) :=
  rfl

/-- If $U : \mathbb{N} \to \Omega \to \mathbb{R}$ has measurable coordinates whose joint law under
$\mu$ is invariant under `Equiv.Perm.finitary ℕ`, then Kingman's paint-box partition $\Pi_{p, U}$ is
an exchangeable random partition under $\mu$. -/
theorem isExchangeablePartition_paintboxPartition {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : ℕ → Ω → ℝ} (hU : ∀ j : ℕ, Measurable (U j))
    (hexch : ∀ σ ∈ Equiv.Perm.finitary ℕ,
      Measure.map (fun ω j ↦ U (σ j) ω) μ = Measure.map (fun ω j ↦ U j ω) μ)
    (p : ℕ → ℝ) :
    IsExchangeablePartition μ (paintboxPartition p U) :=
  isExchangeablePartition_latentBlockSetoid hU hexch (measurableSet_paintboxInterval p)

/-- If a coordinatewise measurable sequence $U : \mathbb{N} \to \Omega \to \mathbb{R}$ has
exchangeable path map `ProbabilityTheory.IsExchangeable` under $\mu$, then $\Pi_{p, U}$ is an
exchangeable random partition under $\mu$. -/
theorem IsExchangeable.isExchangeablePartition_paintboxPartition {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : ℕ → Ω → ℝ} (hexch : IsExchangeable (fun ω j ↦ U j ω) μ)
    (hU : ∀ j : ℕ, Measurable (U j)) (p : ℕ → ℝ) :
    IsExchangeablePartition μ (paintboxPartition p U) :=
  ProbabilityTheory.isExchangeablePartition_paintboxPartition hU
    (fun σ _ ↦ hexch.map_comp_perm σ) p

/-- Under the i.i.d. infinite product measure $\bigotimes_{j \in \mathbb{N}} \nu$ for a probability
measure $\nu$ on $\mathbb{R}$, Kingman's paint-box partition `ProbabilityTheory.paintboxSetoid` is
exchangeable. -/
theorem isExchangeablePartition_paintboxPartition_infinitePi (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (p : ℕ → ℝ) :
    IsExchangeablePartition (Measure.infinitePi (fun _ : ℕ ↦ ν)) (paintboxSetoid p) :=
  isExchangeablePartition_latentBlockSetoid_infinitePi ν (measurableSet_paintboxInterval p)

end ProbabilityTheory

end PaintboxConstruction

section SLLNLatentBlocks

open Function Filter MeasureTheory

namespace ProbabilityTheory

/-- The latent vertex set $V_S(X, \omega) = \{j \in \mathbb{N} \mid X_j(\omega) \in S\}$ of indices
where a sample sequence $j \mapsto X_j(\omega)$ visits $S \subseteq \mathcal{S}$. -/
def latentVertexSet {Ω 𝒮 : Type*} (S : Set 𝒮) (X : ℕ → Ω → 𝒮) (ω : Ω) : Set ℕ :=
  {j : ℕ | X j ω ∈ S}

/-- Unfolding formula for `ProbabilityTheory.latentVertexSet`. -/
lemma latentVertexSet_def {Ω 𝒮 : Type*} (S : Set 𝒮) (X : ℕ → Ω → 𝒮) (ω : Ω) :
    latentVertexSet S X ω = {j : ℕ | X j ω ∈ S} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.latentVertexSet`. -/
@[simp, grind =]
lemma mem_latentVertexSet_iff {Ω 𝒮 : Type*} {S : Set 𝒮} {X : ℕ → Ω → 𝒮} {ω : Ω} {j : ℕ} :
    j ∈ latentVertexSet S X ω ↔ X j ω ∈ S :=
  Iff.rfl

/-- Real indicator-sum formula for `ProbabilityTheory.natInitialCount` on
`ProbabilityTheory.latentVertexSet`. -/
theorem cast_natInitialCount_latentVertexSet {Ω 𝒮 : Type*} (S : Set 𝒮) (X : ℕ → Ω → 𝒮)
    (ω : Ω) (n : ℕ) :
    (natInitialCount (latentVertexSet S X ω) n : ℝ) =
      ∑ k ∈ Finset.range n, S.indicator (1 : 𝒮 → ℝ) (X k ω) := by
  rw [natInitialCount_def]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : X k ω ∈ S <;> simp [hk]

/-- **Strong Law of Large Numbers for a single latent vertex set**: if $(X_j)_{j \in \mathbb{N}}$ is
pairwise independent with each $X_j$ identically distributed to $X_0$ on a probability space
$(\Omega, \mu)$, then for every measurable set $S \subseteq \mathcal{S}$, $\mu$-almost surely
$V_S(X, \omega)$ has asymptotic natural density $\mu_{\mathbb{R}}(X_0^{-1}(S))$. -/
theorem ae_hasAsymptoticDensity_latentVertexSet {Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒮} {S : Set 𝒮} (hS : MeasurableSet S)
    (hindep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, HasAsymptoticDensity (latentVertexSet S X ω) (μ.real (X 0 ⁻¹' S)) := by
  let g : 𝒮 → ℝ := S.indicator 1
  have hg : Measurable g := measurable_const.indicator hS
  let Y : ℕ → Ω → ℝ := fun i ↦ g ∘ X i
  have hX0 : AEMeasurable (X 0) μ := (hident 0).aemeasurable_fst
  have hY_indep : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) μ) :=
    fun _ _ hij ↦ (hindep hij).comp hg hg
  have hY_ident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) μ μ :=
    fun i ↦ (hident i).comp hg
  have hY0_eq : Y 0 = (X 0 ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : X 0 ω ∈ S <;> simp [Y, g, hω]
  have hS0 : NullMeasurableSet (X 0 ⁻¹' S) μ := hX0.nullMeasurable hS
  have hY0_int : Integrable (Y 0) μ := by
    rw [hY0_eq]
    exact (integrable_const (1 : ℝ)).indicator₀ hS0
  have hint_eq : ∫ ω, Y 0 ω ∂μ = μ.real (X 0 ⁻¹' S) := by
    rw [hY0_eq, integral_indicator₀ hS0, setIntegral_const, smul_eq_mul, mul_one]
  filter_upwards [strong_law_ae_real Y hY0_int hY_indep hY_ident] with ω hω
  rw [← hint_eq, hasAsymptoticDensity_iff]
  refine Tendsto.congr (fun n ↦ ?_) hω
  simp [natInitialDensity_def, cast_natInitialCount_latentVertexSet, Y, g, div_eq_inv_mul]

/-- **Countable simultaneous Strong Law of Large Numbers for latent vertex sets**: for any sequence
of measurable sets $(S_i)_{i \in \mathbb{N}}$ in $\mathcal{S}$ and any pairwise independent
sequence $(X_j)_{j \in \mathbb{N}}$ with $X_j$ identically distributed to $X_0$, $\mu$-almost surely
for all $i \in \mathbb{N}$ simultaneously, $V_{S_i}(X, \omega)$ has asymptotic natural density
$\mu_{\mathbb{R}}(X_0^{-1}(S_i))$. -/
theorem ae_forall_hasAsymptoticDensity_latentVertexSet {Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒮} {S : ℕ → Set 𝒮} (hS : ∀ i : ℕ, MeasurableSet (S i))
    (hindep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, ∀ i : ℕ, HasAsymptoticDensity (latentVertexSet (S i) X ω) (μ.real (X 0 ⁻¹' S i)) :=
  ae_all_iff.mpr fun i ↦ ae_hasAsymptoticDensity_latentVertexSet (hS i) hindep hident

/-- Almost surely, for every $i \in \mathbb{N}$ with $0 < \mu_{\mathbb{R}}(X_0^{-1}(S_i))$, the
latent vertex set $V_{S_i}(X, \omega)$ is infinite. -/
theorem ae_forall_infinite_latentVertexSet_of_pos {Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒮} {S : ℕ → Set 𝒮} (hS : ∀ i : ℕ, MeasurableSet (S i))
    (hindep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, ∀ i : ℕ, 0 < μ.real (X 0 ⁻¹' S i) → (latentVertexSet (S i) X ω).Infinite := by
  filter_upwards [ae_forall_hasAsymptoticDensity_latentVertexSet hS hindep hident] with ω hω i hi
  exact (hω i).infinite_of_pos hi

/-- Almost surely, for every $i \in \mathbb{N}$ with $0 < \mu_{\mathbb{R}}(X_0^{-1}(S_i))$, the
initial count $N_{V_{S_i}(X, \omega)}(n)$ tends to $+\infty$ as $n \to \infty$. -/
theorem ae_forall_tendsto_natInitialCount_latentVertexSet_atTop_of_pos {Ω 𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒮} {S : ℕ → Set 𝒮} (hS : ∀ i : ℕ, MeasurableSet (S i))
    (hindep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, ∀ i : ℕ, 0 < μ.real (X 0 ⁻¹' S i) →
      Tendsto (natInitialCount (latentVertexSet (S i) X ω)) atTop atTop := by
  filter_upwards [ae_forall_hasAsymptoticDensity_latentVertexSet hS hindep hident] with ω hω i hi
  exact (hω i).tendsto_natInitialCount_atTop_of_pos hi

/-- For any pairwise disjoint sequence of measurable sets $(S_i)_{i \in \mathbb{N}}$ in
$\mathcal{S}$ and any measurable map $X_0 : \Omega \to \mathcal{S}$ on a probability space
$(\Omega, \mu)$, the hit probabilities $p_i = \mu_{\mathbb{R}}(X_0^{-1}(S_i))$ form a
sub-probability weight sequence ($p \in \mathcal{A}$). -/
theorem isSubProbWeightSeq_measureReal_preimage {Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X₀ : Ω → 𝒮} (hX₀ : Measurable X₀) {S : ℕ → Set 𝒮}
    (hS : ∀ i : ℕ, MeasurableSet (S i)) (hdisj : Pairwise (Disjoint on S)) :
    IsSubProbWeightSeq (fun i ↦ μ.real (X₀ ⁻¹' S i)) := by
  have hnonneg : ∀ i : ℕ, 0 ≤ μ.real (X₀ ⁻¹' S i) := fun _ ↦ measureReal_nonneg
  have hsum_le : ∀ F : Finset ℕ, ∑ i ∈ F, μ.real (X₀ ⁻¹' S i) ≤ 1 := by
    intro F
    have hdisjF : (F : Set ℕ).PairwiseDisjoint (fun i ↦ X₀ ⁻¹' S i) :=
      fun _ _ _ _ hij ↦ (hdisj hij).preimage X₀
    rw [← measureReal_biUnion_finset hdisjF (fun i _ ↦ hX₀ (hS i))]
    exact measureReal_le_one
  have hsummable : Summable (fun i ↦ μ.real (X₀ ⁻¹' S i)) :=
    summable_of_sum_le hnonneg hsum_le
  exact isSubProbWeightSeq_iff.mpr ⟨hnonneg, hsummable, hsummable.tsum_le_of_sum_le hsum_le⟩

/-- Countable additivity of `Measure.real` on the preimages of a pairwise disjoint countable family
of measurable sets $(S_i)_{i \in \iota}$. -/
theorem measureReal_preimage_iUnion {ι Ω 𝒮 : Type*} [Countable ι] [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X₀ : Ω → 𝒮} (hX₀ : Measurable X₀) {S : ι → Set 𝒮}
    (hS : ∀ i : ι, MeasurableSet (S i)) (hdisj : Pairwise (Disjoint on S)) :
    μ.real (X₀ ⁻¹' (⋃ i : ι, S i)) = ∑' i : ι, μ.real (X₀ ⁻¹' S i) := by
  have hpre : X₀ ⁻¹' (⋃ i : ι, S i) = ⋃ i : ι, X₀ ⁻¹' S i := Set.preimage_iUnion
  have hdisj' : Pairwise (Disjoint on fun i : ι ↦ X₀ ⁻¹' S i) :=
    fun _ _ hij ↦ (hdisj hij).preimage X₀
  rw [hpre, Measure.real_def, measure_iUnion hdisj' (fun i ↦ hX₀ (hS i)),
    ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top μ (X₀ ⁻¹' S i))]
  rfl

/-- For a pairwise disjoint sequence of measurable sets $(S_i)_{i \in \mathbb{N}}$ and a measurable
map $X_0 : \Omega \to \mathcal{S}$ on a probability space $(\Omega, \mu)$, the real measure of
$X_0^{-1}((\bigcup_{i=0}^\infty S_i)^c)$ equals the deficit weight $\Delta(p)$ of
$p_i = \mu_{\mathbb{R}}(X_0^{-1}(S_i))$. -/
theorem measureReal_preimage_compl_iUnion_eq_deficitWeight {Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X₀ : Ω → 𝒮} (hX₀ : Measurable X₀) {S : ℕ → Set 𝒮}
    (hS : ∀ i : ℕ, MeasurableSet (S i)) (hdisj : Pairwise (Disjoint on S)) :
    μ.real (X₀ ⁻¹' (⋃ i : ℕ, S i)ᶜ) = deficitWeight (fun i ↦ μ.real (X₀ ⁻¹' S i)) := by
  have hmeas : MeasurableSet (X₀ ⁻¹' (⋃ i : ℕ, S i)) := hX₀ (MeasurableSet.iUnion hS)
  rw [Set.preimage_compl, measureReal_compl hmeas,
    measureReal_preimage_iUnion μ hX₀ hS hdisj, deficitWeight_def]
  simp

/-- The latent vertex set of the dust region $(\bigcup_{i=0}^\infty S_i)^c$ equals the complement
of $\bigcup_{i=0}^\infty V_{S_i}(X, \omega)$. -/
theorem latentVertexSet_compl_iUnion {Ω 𝒮 : Type*} (S : ℕ → Set 𝒮) (X : ℕ → Ω → 𝒮) (ω : Ω) :
    latentVertexSet (⋃ i : ℕ, S i)ᶜ X ω = (⋃ i : ℕ, latentVertexSet (S i) X ω)ᶜ := by
  ext j
  simp [latentVertexSet]

/-- **Dust vertex set asymptotic density**: for a pairwise disjoint sequence of measurable sets
$(S_i)_{i \in \mathbb{N}}$ and a pairwise independent sequence $(X_j)_{j \in \mathbb{N}}$ with $X_0$
measurable and $X_j$ identically distributed to $X_0$, the dust set
$V_{(\bigcup_{i=0}^\infty S_i)^c}(X, \omega)$ almost surely has asymptotic natural density
$\Delta(i \mapsto \mu_{\mathbb{R}}(X_0^{-1}(S_i)))$. -/
theorem ae_hasAsymptoticDensity_latentVertexSet_compl_iUnion {Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒮} (hX₀ : Measurable (X 0)) {S : ℕ → Set 𝒮}
    (hS : ∀ i : ℕ, MeasurableSet (S i)) (hdisj : Pairwise (Disjoint on S))
    (hindep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, HasAsymptoticDensity (latentVertexSet (⋃ i : ℕ, S i)ᶜ X ω)
      (deficitWeight (fun i ↦ μ.real (X 0 ⁻¹' S i))) := by
  rw [← measureReal_preimage_compl_iUnion_eq_deficitWeight μ hX₀ hS hdisj]
  exact ae_hasAsymptoticDensity_latentVertexSet (MeasurableSet.iUnion hS).compl hindep hident

/-- **Tail union asymptotic density for latent vertex sets**: for any sequence of measurable sets
$(S_i)_{i \in \mathbb{N}}$, the tail union $\bigcup_{i > M} V_{S_i}(X, \omega)$ almost surely has
asymptotic natural density $\mu_{\mathbb{R}}(X_0^{-1}(\bigcup_{i > M} S_i))$. -/
theorem ae_hasAsymptoticDensity_biUnion_latentVertexSet_gt {Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒮} {S : ℕ → Set 𝒮} (hS : ∀ i : ℕ, MeasurableSet (S i))
    (hindep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ) (M : ℕ) :
    ∀ᵐ ω ∂μ, HasAsymptoticDensity (⋃ i > M, latentVertexSet (S i) X ω)
      (μ.real (X 0 ⁻¹' (⋃ i > M, S i))) := by
  have hmeas : MeasurableSet (⋃ i > M, S i) :=
    MeasurableSet.biUnion (Set.to_countable _) (fun i _ ↦ hS i)
  have heq : ∀ ω, (⋃ i > M, latentVertexSet (S i) X ω) = latentVertexSet (⋃ i > M, S i) X ω := by
    intro ω
    ext j
    simp [latentVertexSet]
  filter_upwards [ae_hasAsymptoticDensity_latentVertexSet hmeas hindep hident] with ω hω
  rwa [heq ω]

/-- For a pairwise disjoint sequence of measurable sets $(S_i)_{i \in \mathbb{N}}$ and a measurable
map $X_0 : \Omega \to \mathcal{S}$ on a finite measure space, the real measure of the tail union
preimage $X_0^{-1}(\bigcup_{i > M} S_i)$ equals $\sum_{i > M} \mu_{\mathbb{R}}(X_0^{-1}(S_i))$. -/
theorem measureReal_preimage_biUnion_gt_eq_tsum {Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X₀ : Ω → 𝒮} (hX₀ : Measurable X₀) {S : ℕ → Set 𝒮}
    (hS : ∀ i : ℕ, MeasurableSet (S i)) (hdisj : Pairwise (Disjoint on S)) (M : ℕ) :
    μ.real (X₀ ⁻¹' (⋃ i > M, S i)) = ∑' i : {i : ℕ // M < i}, μ.real (X₀ ⁻¹' S i.1) := by
  have hu : (⋃ i > M, S i) = ⋃ i : {i : ℕ // M < i}, S i.1 := by ext; simp
  have hdisj' : Pairwise (Disjoint on fun i : {i : ℕ // M < i} ↦ S i.1) :=
    fun _ _ hij ↦ hdisj (Subtype.ext_iff.not.mp hij)
  rw [hu]
  exact measureReal_preimage_iUnion μ hX₀ (S := fun i : {i : ℕ // M < i} ↦ S i.1)
    (fun i ↦ hS i.1) hdisj'

/-- Almost surely, for every cutoff $M \in \mathbb{N}$ simultaneously, the tail union
$\bigcup_{i > M} V_{S_i}(X, \omega)$ of a pairwise disjoint sequence of measurable sets
$(S_i)_{i \in \mathbb{N}}$ has asymptotic natural density
$\sum_{i > M} \mu_{\mathbb{R}}(X_0^{-1}(S_i))$. -/
theorem ae_forall_hasAsymptoticDensity_biUnion_latentVertexSet_gt_tsum {Ω 𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒮} (hX₀ : Measurable (X 0)) {S : ℕ → Set 𝒮}
    (hS : ∀ i : ℕ, MeasurableSet (S i)) (hdisj : Pairwise (Disjoint on S))
    (hindep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, ∀ M : ℕ, HasAsymptoticDensity (⋃ i > M, latentVertexSet (S i) X ω)
      (∑' i : {i : ℕ // M < i}, μ.real (X 0 ⁻¹' S i.1)) := by
  refine ae_all_iff.mpr fun M ↦ ?_
  rw [← measureReal_preimage_biUnion_gt_eq_tsum μ hX₀ hS hdisj M]
  exact ae_hasAsymptoticDensity_biUnion_latentVertexSet_gt hS hindep hident M

end ProbabilityTheory

end SLLNLatentBlocks

section PaintboxAsymptoticBlockDensities

open Function MeasureTheory

namespace ProbabilityTheory

/-- The totalized asymptotic density $\beta_k(\pi) = \delta(B_k(\pi))$ of the $k$-th ordered block
of a partition $\pi : \mathrm{Setoid}\,\mathbb{N}$. -/
noncomputable def blockAsymptoticDensity (π : Setoid ℕ) (k : ℕ) : ℝ :=
  setAsymptoticDensity (orderedBlock π k)

/-- Unfolding formula for `ProbabilityTheory.blockAsymptoticDensity` as a sequence. -/
lemma blockAsymptoticDensity_def (π : Setoid ℕ) :
    blockAsymptoticDensity π = fun k ↦ setAsymptoticDensity (orderedBlock π k) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.blockAsymptoticDensity` at block index
$k \in \mathbb{N}$. -/
@[simp, grind =]
lemma blockAsymptoticDensity_apply (π : Setoid ℕ) (k : ℕ) :
    blockAsymptoticDensity π k = setAsymptoticDensity (orderedBlock π k) :=
  rfl

/-- If the $k$-th ordered block $B_k(\pi)$ has asymptotic natural density $d$, then
$\beta_k(\pi) = d$. -/
theorem blockAsymptoticDensity_of_mem {π : Setoid ℕ} {k : ℕ} {d : ℝ}
    (h : HasAsymptoticDensity (orderedBlock π k) d) :
    blockAsymptoticDensity π k = d :=
  h.setAsymptoticDensity_eq

/-- If the $k$-th ordered block $B_k(\pi)$ admits no asymptotic natural density, then
$\beta_k(\pi) = 0$. -/
theorem blockAsymptoticDensity_of_not_exists {π : Setoid ℕ} {k : ℕ}
    (h : ¬ ∃ d : ℝ, HasAsymptoticDensity (orderedBlock π k) d) :
    blockAsymptoticDensity π k = 0 :=
  setAsymptoticDensity_of_not_exists h

/-- For every partition $\pi : \mathrm{Setoid}\,\mathbb{N}$, the sequence of ordered block
asymptotic densities $(\beta_k(\pi))_{k \in \mathbb{N}}$ belongs to $\mathcal{A}$
(`ProbabilityTheory.IsSubProbWeightSeq`). -/
theorem isSubProbWeightSeq_blockAsymptoticDensity (π : Setoid ℕ) :
    IsSubProbWeightSeq (blockAsymptoticDensity π) := by
  classical
  have hnonneg : ∀ k : ℕ, 0 ≤ blockAsymptoticDensity π k :=
    fun k ↦ setAsymptoticDensity_nonneg (orderedBlock π k)
  have hsum_le : ∀ F : Finset ℕ, ∑ k ∈ F, blockAsymptoticDensity π k ≤ 1 := by
    intro F
    let F' := F.filter (fun k ↦ ∃ d : ℝ, HasAsymptoticDensity (orderedBlock π k) d)
    have hsum_eq : ∑ k ∈ F, blockAsymptoticDensity π k = ∑ k ∈ F', blockAsymptoticDensity π k := by
      refine (Finset.sum_subset (Finset.filter_subset _ F) fun k hkF hkF' ↦ ?_).symm
      have hnot : ¬ ∃ d : ℝ, HasAsymptoticDensity (orderedBlock π k) d := by
        simpa [F', hkF] using hkF'
      exact setAsymptoticDensity_of_not_exists hnot
    rw [hsum_eq]
    have hdisj : (F' : Set ℕ).PairwiseDisjoint (orderedBlock π) :=
      fun _ _ _ _ hij ↦ pairwise_disjoint_orderedBlock π hij
    have hdens :
        ∀ k ∈ F', HasAsymptoticDensity (orderedBlock π k) (blockAsymptoticDensity π k) := by
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨d, hd⟩
      rwa [blockAsymptoticDensity_apply, hd.setAsymptoticDensity_eq]
    exact (hasAsymptoticDensity_biUnion_disjoint F' hdisj hdens).le_one
  have hsummable : Summable (blockAsymptoticDensity π) :=
    summable_of_sum_le hnonneg hsum_le
  exact isSubProbWeightSeq_iff.mpr ⟨hnonneg, hsummable, hsummable.tsum_le_of_sum_le hsum_le⟩

/-- The ordered-block index of the $i$-th latent block $\{j \in \mathbb{N} \mid x_j \in S_i\}$ in
$\Pi_S(x)$, defined as $r_{\Pi_S(x)}(\inf \{j \in \mathbb{N} \mid x_j \in S_i\})$. -/
noncomputable def latentBlockLeaderIndex {𝒮 : Type*} (S : ℕ → Set 𝒮) (x : ℕ → 𝒮) (i : ℕ) : ℕ :=
  leaderRank (latentBlockSetoid S x) (sInf {j : ℕ | x j ∈ S i})

/-- Unfolding formula for `ProbabilityTheory.latentBlockLeaderIndex` as a function of the
latent block index. -/
lemma latentBlockLeaderIndex_def {𝒮 : Type*} (S : ℕ → Set 𝒮) (x : ℕ → 𝒮) :
    latentBlockLeaderIndex S x =
      fun i ↦ leaderRank (latentBlockSetoid S x) (sInf {j : ℕ | x j ∈ S i}) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.latentBlockLeaderIndex` at latent index
$i \in \mathbb{N}$. -/
@[simp, grind =]
lemma latentBlockLeaderIndex_apply {𝒮 : Type*} (S : ℕ → Set 𝒮) (x : ℕ → 𝒮) (i : ℕ) :
    latentBlockLeaderIndex S x i =
      leaderRank (latentBlockSetoid S x) (sInf {j : ℕ | x j ∈ S i}) :=
  rfl

/-- For a pairwise disjoint family $S$, the infimum of any nonempty latent block
$\{j \in \mathbb{N} \mid x_j \in S_i\}$ is a block leader of $\Pi_S(x)$. -/
theorem isBlockLeader_sInf_latentBlockSetoid {𝒮 : Type*} {S : ℕ → Set 𝒮}
    (hdisj : Pairwise (Disjoint on S)) {x : ℕ → 𝒮} {i : ℕ}
    (hne : {j : ℕ | x j ∈ S i}.Nonempty) :
    IsBlockLeader (latentBlockSetoid S x) (sInf {j : ℕ | x j ∈ S i}) := by
  have hmem : sInf {j : ℕ | x j ∈ S i} ∈ {j : ℕ | x j ∈ S i} := Nat.sInf_mem hne
  rw [isBlockLeader_iff, blockMin_def, partBlock_latentBlockSetoid_of_mem hdisj hmem]

/-- For a pairwise disjoint family $S$, the ordered block at `latentBlockLeaderIndex S x i` of any
nonempty latent block equals $\{j \in \mathbb{N} \mid x_j \in S_i\}$. -/
theorem orderedBlock_latentBlockLeaderIndex {𝒮 : Type*} {S : ℕ → Set 𝒮}
    (hdisj : Pairwise (Disjoint on S)) {x : ℕ → 𝒮} {i : ℕ}
    (hne : {j : ℕ | x j ∈ S i}.Nonempty) :
    orderedBlock (latentBlockSetoid S x) (latentBlockLeaderIndex S x i) =
      {j : ℕ | x j ∈ S i} := by
  have hmem : sInf {j : ℕ | x j ∈ S i} ∈ {j : ℕ | x j ∈ S i} := Nat.sInf_mem hne
  rw [latentBlockLeaderIndex_apply,
    orderedBlock_of_isBlockLeader (isBlockLeader_sInf_latentBlockSetoid hdisj hne),
    partBlock_latentBlockSetoid_of_mem hdisj hmem]

/-- When $\{j \in \mathbb{N} \mid x_j \in S_i\}$ has positive asymptotic density $p_i > 0$ for a
pairwise disjoint family $S$, the ordered block density at `latentBlockLeaderIndex S x i` equals
$p_i$. -/
theorem blockAsymptoticDensity_latentBlockLeaderIndex {𝒮 : Type*} {S : ℕ → Set 𝒮}
    (hdisj : Pairwise (Disjoint on S)) {x : ℕ → 𝒮} {p : ℕ → ℝ}
    (hdens : ∀ i : ℕ, HasAsymptoticDensity {j : ℕ | x j ∈ S i} (p i))
    {i : ℕ} (hi : 0 < p i) :
    blockAsymptoticDensity (latentBlockSetoid S x) (latentBlockLeaderIndex S x i) = p i := by
  have hne : {j : ℕ | x j ∈ S i}.Nonempty := ((hdens i).infinite_of_pos hi).nonempty
  rw [blockAsymptoticDensity_apply, orderedBlock_latentBlockLeaderIndex hdisj hne,
    (hdens i).setAsymptoticDensity_eq]

/-- If $(S_i)_{i \in \mathbb{N}}$ is pairwise disjoint and $\{j \in \mathbb{N} \mid x_j \in S_i\}$
has asymptotic natural density $p_i$ for every $i \in \mathbb{N}$, then every ordered block
$B_r(\Pi_S(x))$ has asymptotic natural density $\beta_r(\Pi_S(x))$. -/
theorem hasAsymptoticDensity_orderedBlock_latentBlockSetoid {𝒮 : Type*}
    {S : ℕ → Set 𝒮} (hdisj : Pairwise (Disjoint on S)) {x : ℕ → 𝒮} {p : ℕ → ℝ}
    (hdens : ∀ i : ℕ, HasAsymptoticDensity {j : ℕ | x j ∈ S i} (p i)) (r : ℕ) :
    HasAsymptoticDensity (orderedBlock (latentBlockSetoid S x) r)
      (blockAsymptoticDensity (latentBlockSetoid S x) r) := by
  let π := latentBlockSetoid S x
  by_cases hval : IsBlockIndex π r
  · rcases hval with ⟨n, hn, rfl⟩
    by_cases hex : ∃ i : ℕ, x n ∈ S i
    · rcases hex with ⟨i, hni⟩
      have hpart : partBlock π n = {j : ℕ | x j ∈ S i} :=
        partBlock_latentBlockSetoid_of_mem hdisj hni
      rw [blockAsymptoticDensity_apply, orderedBlock_of_isBlockLeader hn, hpart,
        (hdens i).setAsymptoticDensity_eq]
      exact hdens i
    · push Not at hex
      rw [blockAsymptoticDensity_apply, orderedBlock_of_isBlockLeader hn,
        partBlock_latentBlockSetoid_of_notMem hdisj hex, setAsymptoticDensity_singleton]
      exact hasAsymptoticDensity_singleton n
  · rw [blockAsymptoticDensity_apply, orderedBlock_of_not_isBlockIndex hval,
      setAsymptoticDensity_empty]
    exact hasAsymptoticDensity_empty

/-- If $(S_i)_{i \in \mathbb{N}}$ is pairwise disjoint, $p \in \mathcal{A}$, and
$\{j \in \mathbb{N} \mid x_j \in S_i\}$ has asymptotic natural density $p_i$ for every
$i \in \mathbb{N}$, then the decreasing rearrangement of $\beta(\Pi_S(x))$ equals $p^\downarrow$
(`TauCeti.decreasingRearrangement`). -/
theorem decreasingRearrangement_blockAsymptoticDensity_latentBlockSetoid {𝒮 : Type*}
    {S : ℕ → Set 𝒮} (hdisj : Pairwise (Disjoint on S)) {x : ℕ → 𝒮} {p : ℕ → ℝ}
    (hp : IsSubProbWeightSeq p)
    (hdens : ∀ i : ℕ, HasAsymptoticDensity {j : ℕ | x j ∈ S i} (p i)) :
    TauCeti.decreasingRearrangement (blockAsymptoticDensity (latentBlockSetoid S x)) =
      TauCeti.decreasingRearrangement p := by
  symm
  rw [decreasingRearrangement_eq_iff hp
    (isSubProbWeightSeq_blockAsymptoticDensity (latentBlockSetoid S x))]
  let π := latentBlockSetoid S x
  let f : {i : ℕ | 0 < p i} → {k : ℕ | 0 < blockAsymptoticDensity π k} := fun i ↦
    ⟨latentBlockLeaderIndex S x i.1, by
      rw [Set.mem_ofPred_eq, blockAsymptoticDensity_latentBlockLeaderIndex hdisj hdens i.2]
      exact i.2⟩
  have hinj : Function.Injective f := by
    intro i₁ i₂ heq; ext
    have hne₁ : {j : ℕ | x j ∈ S i₁.1}.Nonempty := ((hdens i₁.1).infinite_of_pos i₁.2).nonempty
    have hne₂ : {j : ℕ | x j ∈ S i₂.1}.Nonempty := ((hdens i₂.1).infinite_of_pos i₂.2).nonempty
    have hob := congrArg (orderedBlock π) (congrArg Subtype.val heq)
    rw [orderedBlock_latentBlockLeaderIndex hdisj hne₁,
      orderedBlock_latentBlockLeaderIndex hdisj hne₂] at hob
    rcases hne₁ with ⟨j, hj₁⟩
    have hj₂ : j ∈ {j : ℕ | x j ∈ S i₂.1} := hob ▸ hj₁
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hj₁ hj₂
  have hsurj : Function.Surjective f := by
    rintro ⟨k, hk : 0 < blockAsymptoticDensity π k⟩
    have hval : IsBlockIndex π k := by
      by_contra hnot
      have h0 : blockAsymptoticDensity π k = 0 := by
        rw [blockAsymptoticDensity_apply, orderedBlock_of_not_isBlockIndex hnot,
          setAsymptoticDensity_empty]
      linarith
    rcases hval with ⟨n, hn, rfl⟩
    have hex : ∃ i : ℕ, x n ∈ S i := by
      by_contra! hnot
      have h0 : blockAsymptoticDensity π (leaderRank π n) = 0 := by
        rw [blockAsymptoticDensity_apply, orderedBlock_of_isBlockLeader hn,
          partBlock_latentBlockSetoid_of_notMem hdisj hnot, setAsymptoticDensity_singleton]
      linarith
    rcases hex with ⟨i, hni⟩
    have hpart : partBlock π n = {j : ℕ | x j ∈ S i} :=
      partBlock_latentBlockSetoid_of_mem hdisj hni
    have hn_eq : n = sInf {j : ℕ | x j ∈ S i} := by
      have h1 : blockMin π n = n := isBlockLeader_iff.mp hn
      rw [blockMin_def, hpart] at h1
      exact h1.symm
    have hpi : 0 < p i := by
      rwa [blockAsymptoticDensity_apply, orderedBlock_of_isBlockLeader hn, hpart,
        (hdens i).setAsymptoticDensity_eq] at hk
    refine ⟨⟨i, hpi⟩, Subtype.ext ?_⟩
    dsimp only [f]
    rw [latentBlockLeaderIndex_apply, ← hn_eq]
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩,
    fun i ↦ blockAsymptoticDensity_latentBlockLeaderIndex hdisj hdens i.2⟩

/-- For a pairwise disjoint sequence of measurable sets $(S_i)_{i \in \mathbb{N}}$ and a pairwise
independent sequence $(X_j)_{j \in \mathbb{N}}$ with $X_j$ identically distributed to $X_0$,
$\mu$-almost surely every ordered block of $\Pi_S(j \mapsto X_j(\omega))$ possesses an asymptotic
natural density equal to $\beta_r(\Pi_S(j \mapsto X_j(\omega)))$. -/
theorem ae_forall_hasAsymptoticDensity_orderedBlock_latentBlockSetoid {Ω 𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒮} {S : ℕ → Set 𝒮}
    (hS : ∀ i : ℕ, MeasurableSet (S i)) (hdisj : Pairwise (Disjoint on S))
    (hindep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, ∀ r : ℕ,
      HasAsymptoticDensity (orderedBlock (latentBlockSetoid S (fun j ↦ X j ω)) r)
        (blockAsymptoticDensity (latentBlockSetoid S (fun j ↦ X j ω)) r) := by
  filter_upwards [ae_forall_hasAsymptoticDensity_latentVertexSet hS hindep hident] with ω hω r
  exact hasAsymptoticDensity_orderedBlock_latentBlockSetoid hdisj hω r

/-- **Almost-sure decreasing rearrangement of latent block asymptotic densities**: if
$(S_i)_{i \in \mathbb{N}}$ are pairwise disjoint measurable sets and $(X_j)_{j \in \mathbb{N}}$ is
pairwise independent with $X_0$ measurable and $X_j$ identically distributed to $X_0$, then
$\mu$-almost surely $\beta(\Pi_S(j \mapsto X_j(\omega)))^\downarrow = p^\downarrow$ where
$p_i = \mu_{\mathbb{R}}(X_0^{-1}(S_i))$. -/
theorem ae_decreasingRearrangement_blockAsymptoticDensity_latentBlockSetoid {Ω 𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒮} (hX₀ : Measurable (X 0)) {S : ℕ → Set 𝒮}
    (hS : ∀ i : ℕ, MeasurableSet (S i)) (hdisj : Pairwise (Disjoint on S))
    (hindep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ,
      TauCeti.decreasingRearrangement
        (blockAsymptoticDensity (latentBlockSetoid S (fun j ↦ X j ω))) =
        TauCeti.decreasingRearrangement (fun i ↦ μ.real (X 0 ⁻¹' S i)) := by
  have hp : IsSubProbWeightSeq (fun i ↦ μ.real (X 0 ⁻¹' S i)) :=
    isSubProbWeightSeq_measureReal_preimage μ hX₀ hS hdisj
  filter_upwards [ae_forall_hasAsymptoticDensity_latentVertexSet hS hindep hident] with ω hω
  exact decreasingRearrangement_blockAsymptoticDensity_latentBlockSetoid hdisj hp hω

/-- **Kingman's paint-box asymptotic block frequencies**: if $p \in \mathcal{A}$ and
$(U_j)_{j \in \mathbb{N}}$ is pairwise independent with $U_j$ identically distributed to $U_0$ and
$\mu_{\mathbb{R}}(U_0^{-1}(I_i(p))) = p_i$ for every $i \in \mathbb{N}$, then $\mu$-almost surely
$\beta(\Pi_{p, U}(\omega))^\downarrow = p^\downarrow$. -/
theorem ae_decreasingRearrangement_blockAsymptoticDensity_paintboxPartition {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℕ → Ω → ℝ} {p : ℕ → ℝ} (hp : IsSubProbWeightSeq p)
    (hindep : Pairwise (fun i j ↦ IndepFun (U i) (U j) μ))
    (hident : ∀ i : ℕ, IdentDistrib (U i) (U 0) μ μ)
    (hU₀ : ∀ i : ℕ, μ.real (U 0 ⁻¹' paintboxInterval p i) = p i) :
    ∀ᵐ ω ∂μ,
      TauCeti.decreasingRearrangement (blockAsymptoticDensity (paintboxPartition p U ω)) =
        TauCeti.decreasingRearrangement p := by
  have hS : ∀ i : ℕ, MeasurableSet (paintboxInterval p i) := measurableSet_paintboxInterval p
  have hdisj : Pairwise (Disjoint on paintboxInterval p) := pairwise_disjoint_paintboxInterval hp
  filter_upwards [ae_forall_hasAsymptoticDensity_latentVertexSet hS hindep hident] with ω hω
  have hdens : ∀ i : ℕ, HasAsymptoticDensity {j : ℕ | U j ω ∈ paintboxInterval p i} (p i) := by
    intro i
    simpa only [latentVertexSet_def, hU₀ i] using hω i
  exact decreasingRearrangement_blockAsymptoticDensity_latentBlockSetoid hdisj hp hdens

/-- For $p \in \mathcal{A}^\downarrow$, if $(U_j)_{j \in \mathbb{N}}$ is pairwise independent with
$U_j$ identically distributed to $U_0$ and $\mu_{\mathbb{R}}(U_0^{-1}(I_i(p))) = p_i$ for every
$i \in \mathbb{N}$, then $\mu$-almost surely $\beta(\Pi_{p, U}(\omega))^\downarrow = p$. -/
theorem ae_decreasingRearrangement_paintboxPartition_eq_self
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℕ → Ω → ℝ} {p : ℕ → ℝ} (hp : IsDecreasingWeightSeq p)
    (hindep : Pairwise (fun i j ↦ IndepFun (U i) (U j) μ))
    (hident : ∀ i : ℕ, IdentDistrib (U i) (U 0) μ μ)
    (hU₀ : ∀ i : ℕ, μ.real (U 0 ⁻¹' paintboxInterval p i) = p i) :
    ∀ᵐ ω ∂μ,
      TauCeti.decreasingRearrangement (blockAsymptoticDensity (paintboxPartition p U ω)) = p := by
  filter_upwards [ae_decreasingRearrangement_blockAsymptoticDensity_paintboxPartition
    hp.isSubProbWeightSeq hindep hident hU₀] with ω hω
  rwa [hp.decreasingRearrangement_eq_self] at hω

/-- Under the uniform probability measure $\mathrm{vol}|_{[0, 1)}$ on $[0, 1)$, the real measure of
the paint-box interval $I_i(p)$ for $p \in \mathcal{A}$ equals $p_i$. -/
theorem volume_restrict_Ico_real_paintboxInterval {p : ℕ → ℝ} (hp : IsSubProbWeightSeq p) (i : ℕ) :
    (volume.restrict (Set.Ico 0 1)).real (paintboxInterval p i) = p i := by
  rw [measureReal_restrict_apply (measurableSet_paintboxInterval p i),
    Set.inter_eq_left.mpr (paintboxInterval_subset_Ico hp i),
    Measure.real_def, volume_paintboxInterval, ENNReal.toReal_ofReal (hp.nonneg i)]

/-- If $U_0 : \Omega \to \mathbb{R}$ is measurable with uniform law $\mathrm{vol}|_{[0, 1)}$ under
$\mu$, then $\mu_{\mathbb{R}}(U_0^{-1}(I_i(p))) = p_i$ for every $p \in \mathcal{A}$ and
$i \in \mathbb{N}$. -/
theorem measureReal_preimage_paintboxInterval_of_map_eq_restrict_Ico {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {U₀ : Ω → ℝ} (hU₀ : Measurable U₀)
    (hlaw : Measure.map U₀ μ = volume.restrict (Set.Ico 0 1))
    {p : ℕ → ℝ} (hp : IsSubProbWeightSeq p) (i : ℕ) :
    μ.real (U₀ ⁻¹' paintboxInterval p i) = p i := by
  have hmap :
      (Measure.map U₀ μ).real (paintboxInterval p i) = μ.real (U₀ ⁻¹' paintboxInterval p i) := by
    simp [Measure.real_def, Measure.map_apply hU₀ (measurableSet_paintboxInterval p i)]
  rw [← hmap, hlaw, volume_restrict_Ico_real_paintboxInterval hp i]

/-- **Kingman's paint-box theorem for $\mathrm{Uniform}[0, 1)$ samples**: if $p \in
\mathcal{A}^\downarrow$ and $(U_j)_{j \in \mathbb{N}}$ is pairwise independent with $U_0$
measurable, $\mu \circ U_0^{-1} = \mathrm{vol}|_{[0, 1)}$, and $U_j$ identically distributed to
$U_0$, then $\mu$-almost surely $\beta(\Pi_{p, U}(\omega))^\downarrow = p$. -/
theorem ae_decreasingRearrangement_paintboxPartition_of_uniform_Ico
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℕ → Ω → ℝ} (hU₀ : Measurable (U 0))
    (hlaw : Measure.map (U 0) μ = volume.restrict (Set.Ico 0 1))
    {p : ℕ → ℝ} (hp : IsDecreasingWeightSeq p)
    (hindep : Pairwise (fun i j ↦ IndepFun (U i) (U j) μ))
    (hident : ∀ i : ℕ, IdentDistrib (U i) (U 0) μ μ) :
    ∀ᵐ ω ∂μ,
      TauCeti.decreasingRearrangement (blockAsymptoticDensity (paintboxPartition p U ω)) = p :=
  ae_decreasingRearrangement_paintboxPartition_eq_self hp hindep hident
    (measureReal_preimage_paintboxInterval_of_map_eq_restrict_Ico hU₀ hlaw hp.isSubProbWeightSeq)

end ProbabilityTheory

end PaintboxAsymptoticBlockDensities
