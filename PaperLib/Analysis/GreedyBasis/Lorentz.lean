/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GreedyBasis.ApproximationClass
public import PaperLib.Analysis.GreedyBasis.Truncation

/-!
# Decreasing Coordinate Rearrangements and Discrete Lorentz Classes

Develops generic extended-norm class embeddings, the canonical decreasing coordinate rearrangement
$c^*_i(x)$ along greedy orderings of a semi-normalized Markushevich basis in a quasi-Banach space,
unconditional convergence of greedy projections, weighted discrete Lorentz quasi-norms and classes
$\ell_w^q(\mathcal{B}, X)$ for $q \in (0, \infty]$, equivalent-norm transfer under `WithRenorm`, and
democracy monotonicity and `p`-Banach doubling properties.

## Main declarations

- `GreedyBasis.HasClassEmbedding`, `GreedyBasis.HasClassEquiv`,
  `GreedyBasis.hasClassEmbedding_iff_subset`,
  `GreedyBasis.hasApproxEmbedding_iff_hasClassEmbedding`,
  `GreedyBasis.hasApproxEquiv_iff_hasClassEquiv`
- `GreedyBasis.MarkushevichBasis.exists_isGreedyOrdering`,
  `GreedyBasis.MarkushevichBasis.norm_coord_greedyOrdering_eq`,
  `GreedyBasis.MarkushevichBasis.decreasingCoord`,
  `GreedyBasis.MarkushevichBasis.decreasingCoord_eq_of_isGreedyOrdering`,
  `GreedyBasis.MarkushevichBasis.decreasingCoord_antitone`,
  `GreedyBasis.MarkushevichBasis.decreasingCoord_zero_eq_zero_iff`,
  `GreedyBasis.MarkushevichBasis.IsUnconditionalWith.tendsto_proj_greedyOrdering`
- `GreedyBasis.MarkushevichBasis.lorentzNorm`, `GreedyBasis.MarkushevichBasis.lorentzClass`,
  `GreedyBasis.MarkushevichBasis.lorentzNorm_eq_zero_iff`,
  `GreedyBasis.MarkushevichBasis.lorentzNorm_mono_weight`,
  `GreedyBasis.MarkushevichBasis.leftDemocracy_mono`,
  `GreedyBasis.MarkushevichBasis.rightDemocracy_mono`,
  `GreedyBasis.MarkushevichBasis.rightDemocracy_two_mul_le`
- `GreedyBasis.MarkushevichBasis.WithRenorm.decreasingCoord_transferBasis`,
  `GreedyBasis.MarkushevichBasis.WithRenorm.lorentzNorm_transferBasis`
- `ZeroAtInftyContinuousMap.markushevichBasis_leftDemocracy_eq_one`,
  `ZeroAtInftyContinuousMap.markushevichBasis_rightDemocracy_eq_one`,
  `ZeroAtInftyContinuousMap.markushevichBasis_decreasingCoord_basis`,
  `ZeroAtInftyContinuousMap.markushevichBasis_lorentzNorm_basis`
-/

public section

open Filter Finset Function Set
open scoped Topology ZeroAtInfty

namespace GreedyBasis

/-! ### Section 1: Generic extended-norm class embeddings and equivalences -/

section ClassEmbedding

variable {X : Type*}

/-- Continuous embedding between extended-norm classes `{x : X | N₁ x < ⊤}` and
`{x : X | N₂ x < ⊤}`: there exists `C > 0` such that `N₂ x ≤ ENNReal.ofReal C * N₁ x` for all
`x : X`. -/
def HasClassEmbedding (N₁ N₂ : X → ENNReal) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : X, N₂ x ≤ ENNReal.ofReal C * N₁ x

theorem hasClassEmbedding_def (N₁ N₂ : X → ENNReal) :
    HasClassEmbedding N₁ N₂ = (∃ C : ℝ, 0 < C ∧ ∀ x : X, N₂ x ≤ ENNReal.ofReal C * N₁ x) := (rfl)

@[simp, grind =] theorem hasClassEmbedding_iff (N₁ N₂ : X → ENNReal) :
    HasClassEmbedding N₁ N₂ ↔ ∃ C : ℝ, 0 < C ∧ ∀ x : X, N₂ x ≤ ENNReal.ofReal C * N₁ x := Iff.rfl

/-- A continuous class embedding induces set inclusion `{x | N₁ x < ⊤} ⊆ {x | N₂ x < ⊤}`. -/
theorem HasClassEmbedding.subset {N₁ N₂ : X → ENNReal} (h : HasClassEmbedding N₁ N₂) :
    {x : X | N₁ x < ⊤} ⊆ {x : X | N₂ x < ⊤} := by
  obtain ⟨C, _, hle⟩ := h
  exact fun x hx ↦ lt_of_le_of_lt (hle x) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx)

/-- Exact equivalence between the global `ℝ≥0∞` inequality definition of `HasClassEmbedding` and
the classical subset-plus-bounded-inclusion definition ($X_1 \subseteq X_2$ and
$\exists C > 0, \forall x \in X_1, \|x\|_{X_2} \le C \|x\|_{X_1}$). -/
theorem hasClassEmbedding_iff_subset (N₁ N₂ : X → ENNReal) :
    HasClassEmbedding N₁ N₂ ↔
      {x : X | N₁ x < ⊤} ⊆ {x : X | N₂ x < ⊤} ∧
        ∃ C : ℝ, 0 < C ∧ ∀ x ∈ {x : X | N₁ x < ⊤}, N₂ x ≤ ENNReal.ofReal C * N₁ x := by
  refine ⟨fun h ↦ ⟨h.subset, let ⟨C, hC, hle⟩ := h; ⟨C, hC, fun x _ ↦ hle x⟩⟩, ?_⟩
  rintro ⟨_, C, hC, hle⟩; refine ⟨C, hC, fun x ↦ ?_⟩
  by_cases hx : N₁ x < ⊤
  · exact hle x hx
  · rw [top_le_iff.mp (not_lt.mp hx), ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top

theorem HasClassEmbedding.refl (N : X → ENNReal) : HasClassEmbedding N N :=
  ⟨1, zero_lt_one, fun x ↦ by simp⟩

theorem HasClassEmbedding.trans {N₁ N₂ N₃ : X → ENNReal}
    (h₁₂ : HasClassEmbedding N₁ N₂) (h₂₃ : HasClassEmbedding N₂ N₃) :
    HasClassEmbedding N₁ N₃ := by
  obtain ⟨C₁, hC₁, hle₁⟩ := h₁₂; obtain ⟨C₂, hC₂, hle₂⟩ := h₂₃
  refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun x ↦ ?_⟩
  calc N₃ x ≤ ENNReal.ofReal C₂ * N₂ x := hle₂ x
    _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * N₁ x) := mul_le_mul_right (hle₁ x) _
    _ = ENNReal.ofReal (C₂ * C₁) * N₁ x := by rw [← mul_assoc, ENNReal.ofReal_mul hC₂.le]

/-- Criterion for refuting `HasClassEmbedding` by exhibiting elements with unbounded norm ratio. -/
theorem not_hasClassEmbedding_of_ratio_unbounded {N₁ N₂ : X → ENNReal}
    (h : ∀ M : ℝ, 0 < M → ∃ x : X, ENNReal.ofReal M * N₁ x < N₂ x) :
    ¬ HasClassEmbedding N₁ N₂ := by
  rintro ⟨C, hC, hle⟩; obtain ⟨x, hlt⟩ := h C hC; exact not_lt_of_ge (hle x) hlt

/-- Equivalence of two extended-norm classes (`HasClassEmbedding` in both directions). -/
def HasClassEquiv (N₁ N₂ : X → ENNReal) : Prop :=
  HasClassEmbedding N₁ N₂ ∧ HasClassEmbedding N₂ N₁

theorem hasClassEquiv_def (N₁ N₂ : X → ENNReal) :
    HasClassEquiv N₁ N₂ = (HasClassEmbedding N₁ N₂ ∧ HasClassEmbedding N₂ N₁) := (rfl)

@[simp, grind =] theorem hasClassEquiv_iff (N₁ N₂ : X → ENNReal) :
    HasClassEquiv N₁ N₂ ↔ HasClassEmbedding N₁ N₂ ∧ HasClassEmbedding N₂ N₁ := Iff.rfl

theorem HasClassEquiv.refl (N : X → ENNReal) : HasClassEquiv N N :=
  ⟨HasClassEmbedding.refl N, HasClassEmbedding.refl N⟩

theorem HasClassEquiv.symm {N₁ N₂ : X → ENNReal} (h : HasClassEquiv N₁ N₂) : HasClassEquiv N₂ N₁ :=
  ⟨h.2, h.1⟩

theorem HasClassEquiv.trans {N₁ N₂ N₃ : X → ENNReal}
    (h₁₂ : HasClassEquiv N₁ N₂) (h₂₃ : HasClassEquiv N₂ N₃) : HasClassEquiv N₁ N₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

theorem HasClassEquiv.set_eq {N₁ N₂ : X → ENNReal} (h : HasClassEquiv N₁ N₂) :
    {x : X | N₁ x < ⊤} = {x : X | N₂ x < ⊤} :=
  Subset.antisymm h.1.subset h.2.subset

/-- `HasApproxEmbedding` is the specialization of `HasClassEmbedding` to `approxClassNorm`. -/
theorem hasApproxEmbedding_iff_hasClassEmbedding [Norm X]
    (err₁ err₂ : X → ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) :
    HasApproxEmbedding err₁ err₂ ω q ↔
      HasClassEmbedding (fun x ↦ approxClassNorm x (err₁ x) ω q)
        (fun x ↦ approxClassNorm x (err₂ x) ω q) := by
  simp [hasApproxEmbedding_iff, hasClassEmbedding_iff]

/-- `HasApproxEquiv` is the specialization of `HasClassEquiv` to `approxClassNorm`. -/
theorem hasApproxEquiv_iff_hasClassEquiv [Norm X]
    (err₁ err₂ : X → ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) :
    HasApproxEquiv err₁ err₂ ω q ↔
      HasClassEquiv (fun x ↦ approxClassNorm x (err₁ x) ω q)
        (fun x ↦ approxClassNorm x (err₂ x) ω q) := by
  simp [hasApproxEquiv_iff, hasClassEquiv_iff, hasApproxEmbedding_iff, hasClassEmbedding_iff]

end ClassEmbedding

/-! ### Section 2: Decreasing coordinate rearrangements and discrete Lorentz classes -/

namespace MarkushevichBasis

section LorentzClass

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X] (b : MarkushevichBasis 𝕜 X)

/-- Every vector `x` in a quasi-normed space admits a greedy ordering `π : ℕ → ℕ`. -/
theorem exists_isGreedyOrdering {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (x : X) :
    ∃ π : ℕ → ℕ, b.IsGreedyOrdering x π := by
  obtain ⟨π, hπ, _⟩ := (b.isGreedySet_iff_exists_isGreedyOrdering hX x 0 ∅).mp
    ⟨Finset.card_empty, b.isGreedySet_empty x⟩
  exact ⟨π, hπ⟩

private lemma norm_coord_greedyOrdering_le {x : X} {π₁ π₂ : ℕ → ℕ}
    (h₁ : b.IsGreedyOrdering x π₁) (h₂ : b.IsGreedyOrdering x π₂) (i : ℕ) :
    ‖b.coord (π₁ i) x‖ ≤ ‖b.coord (π₂ i) x‖ := by
  classical
  obtain ⟨hinj₁, _, hanti₁⟩ := (b.isGreedyOrdering_iff x π₁).mp h₁
  obtain ⟨hinj₂, hsupp₂, hanti₂⟩ := (b.isGreedyOrdering_iff x π₂).mp h₂
  by_contra hlt; push Not at hlt
  have hmem : ∀ r ∈ Finset.range (i + 1), π₁ r ∈ (Finset.range i).image π₂ := fun r hr ↦ by
    have hle : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hpos : 0 < ‖b.coord (π₁ r) x‖ :=
      (norm_nonneg _).trans_lt (hlt.trans_le (hanti₁ r i hle))
    obtain ⟨s, hs⟩ := hsupp₂ ((b.mem_support).mpr (norm_pos_iff.mp hpos))
    have hsi : s < i := by
      by_contra hge
      have h1 : ‖b.coord (π₁ r) x‖ ≤ ‖b.coord (π₂ i) x‖ := by
        rw [← hs]; exact hanti₂ i s (not_lt.mp hge)
      linarith [hanti₁ r i hle]
    exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hsi, hs⟩
  have hcard : i + 1 ≤ i := by
    calc i + 1 = ((Finset.range (i + 1)).image π₁).card := by
          rw [Finset.card_image_of_injective _ hinj₁, Finset.card_range]
      _ ≤ ((Finset.range i).image π₂).card := Finset.card_le_card fun y hy ↦ by
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy; exact hmem r hr
      _ = i := by rw [Finset.card_image_of_injective _ hinj₂, Finset.card_range]
  omega

/-- Any two greedy orderings `π₁, π₂` of `x` yield identical coordinate magnitudes
`‖coord (π₁ i) x‖ = ‖coord (π₂ i) x‖` at every index `i : ℕ`. -/
theorem norm_coord_greedyOrdering_eq {x : X} {π₁ π₂ : ℕ → ℕ}
    (h₁ : b.IsGreedyOrdering x π₁) (h₂ : b.IsGreedyOrdering x π₂) (i : ℕ) :
    ‖b.coord (π₁ i) x‖ = ‖b.coord (π₂ i) x‖ :=
  le_antisymm (b.norm_coord_greedyOrdering_le h₁ h₂ i) (b.norm_coord_greedyOrdering_le h₂ h₁ i)

/-- The `0`-indexed decreasing rearrangement `c^*_i(x)` of `{‖coord n x‖}_{n ∈ ℕ}` along any greedy
ordering of `x` (so the `k`-th largest coordinate magnitude for `k ≥ 1` is
`b.decreasingCoord hX (k - 1) x`). -/
noncomputable def decreasingCoord {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (i : ℕ) (x : X) : ℝ :=
  ‖b.coord (Classical.choose (b.exists_isGreedyOrdering hX x) i) x‖

theorem decreasingCoord_def {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (i : ℕ) (x : X) :
    b.decreasingCoord hX i x =
      ‖b.coord (Classical.choose (b.exists_isGreedyOrdering hX x) i) x‖ := (rfl)

/-- For every greedy ordering `π` of `x`, `b.decreasingCoord hX i x = ‖b.coord (π i) x‖`. -/
theorem decreasingCoord_eq_of_isGreedyOrdering {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) {x : X} {π : ℕ → ℕ}
    (hπ : b.IsGreedyOrdering x π) (i : ℕ) :
    b.decreasingCoord hX i x = ‖b.coord (π i) x‖ :=
  b.norm_coord_greedyOrdering_eq (Classical.choose_spec (b.exists_isGreedyOrdering hX x)) hπ i

/-- The decreasing coordinate rearrangement `i ↦ b.decreasingCoord hX i x` is antitone. -/
theorem decreasingCoord_antitone {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (x : X) :
    Antitone (fun i ↦ b.decreasingCoord hX i x) := by
  intro i j hij
  exact ((b.isGreedyOrdering_iff _ _).mp
    (Classical.choose_spec (b.exists_isGreedyOrdering hX x))).2.2 i j hij

theorem decreasingCoord_nonneg {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (i : ℕ) (x : X) : 0 ≤ b.decreasingCoord hX i x :=
  norm_nonneg _

/-- Every coordinate magnitude `‖b.coord n x‖` is bounded by `b.decreasingCoord hX 0 x`. -/
theorem norm_coord_le_decreasingCoord_zero {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (n : ℕ) (x : X) : ‖b.coord n x‖ ≤ b.decreasingCoord hX 0 x := by
  obtain ⟨π, hπ⟩ := b.exists_isGreedyOrdering hX x
  rw [b.decreasingCoord_eq_of_isGreedyOrdering hX hπ 0]
  obtain ⟨_, hsupp, hanti⟩ := (b.isGreedyOrdering_iff x π).mp hπ
  by_cases hnz : b.coord n x = 0
  · simp [hnz]
  · obtain ⟨j, rfl⟩ := hsupp ((b.mem_support).mpr hnz); exact hanti 0 j (Nat.zero_le j)

@[simp, grind =] theorem decreasingCoord_zero_vec {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (i : ℕ) :
    b.decreasingCoord hX i (0 : X) = 0 := by
  simp [decreasingCoord_def]

/-- `b.decreasingCoord hX 0 x = 0` if and only if `x = 0`. -/
theorem decreasingCoord_zero_eq_zero_iff {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (x : X) : b.decreasingCoord hX 0 x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ b.total x fun n ↦ norm_eq_zero.mp (le_antisymm
    ((b.norm_coord_le_decreasingCoord_zero hX n x).trans_eq h0) (norm_nonneg _)), ?_⟩
  rintro rfl; exact b.decreasingCoord_zero_vec hX 0

/-- For every basis vector `b n`, `c^*_0(b n) = 1` and `c^*_i(b n) = 0` for all `i ≥ 1`. -/
theorem decreasingCoord_basis {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (n i : ℕ) :
    b.decreasingCoord hX i (b n) = if i = 0 then 1 else 0 := by
  classical
  let π : ℕ → ℕ := Equiv.swap 0 n
  have hπ : b.IsGreedyOrdering (b n) π := by
    rw [b.isGreedyOrdering_iff]
    refine ⟨(Equiv.swap 0 n).injective, fun m hm ↦ ⟨Equiv.swap 0 n m, by simp [π]⟩,
      fun r s hrs ↦ ?_⟩
    by_cases hr0 : r = 0
    · subst hr0
      have h0 : ‖b.coord (π 0) (b n)‖ = 1 := by simp [π]
      rw [h0]
      by_cases hs0 : s = 0
      · subst hs0; simp [π]
      · have hne : π s ≠ n := fun h ↦ hs0 ((Equiv.swap 0 n).injective (by simpa [π] using h))
        simp [b.biorthogonal_ne hne]
    · have hs0 : s ≠ 0 := by omega
      have hner : π r ≠ n := fun h ↦ hr0 ((Equiv.swap 0 n).injective (by simpa [π] using h))
      have hnes : π s ≠ n := fun h ↦ hs0 ((Equiv.swap 0 n).injective (by simpa [π] using h))
      simp [b.biorthogonal_ne hner, b.biorthogonal_ne hnes]
  rw [b.decreasingCoord_eq_of_isGreedyOrdering hX hπ i]
  split_ifs with hi0
  · subst hi0; simp [π]
  · have hne : π i ≠ n := fun h ↦ hi0 ((Equiv.swap 0 n).injective (by simpa [π] using h))
    simp [b.biorthogonal_ne hne]

/-- For a `K_u`-unconditional Markushevich basis in a quasi-normed space, the greedy sums
`P_{(range m).image π}(x)` converge to `x` along every greedy ordering `π` of `x`. -/
theorem IsUnconditionalWith.tendsto_proj_greedyOrdering {b : MarkushevichBasis 𝕜 X} {K K_u : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hu : b.IsUnconditionalWith K_u)
    {x : X} {π : ℕ → ℕ} (hπ : b.IsGreedyOrdering x π) :
    Tendsto (fun m ↦ b.proj ((Finset.range m).image π) x) atTop (𝓝 x) := by
  classical
  obtain ⟨hKu_pos, hu_bound⟩ := (b.isUnconditionalWith_iff K_u).mp hu
  obtain ⟨_, hsupp, _⟩ := (b.isGreedyOrdering_iff x π).mp hπ
  rw [hX.tendsto_iff_norm_sub_tendsto, Metric.tendsto_atTop]; intro ε hε
  have hK : 0 < K := zero_lt_one.trans_le hX.one_le
  have hCpos : 0 < K * (1 + K * (K_u + K_u)) := by positivity
  have hmem : x ∈ closure (Submodule.span 𝕜 (Set.range b) : Set X) := b.dense_span x
  rw [mem_closure_iff_nhds_basis (hX.nhds_hasBasis x)] at hmem
  obtain ⟨y, hy_span, hy_dist⟩ := hmem (ε / (K * (1 + K * (K_u + K_u)))) (div_pos hε hCpos)
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
  obtain ⟨f, rfl⟩ := hy_span
  let y : X := f.sum fun i a ↦ a • b i
  let T : Finset ℕ := f.support.filter (fun n ↦ b.coord n x ≠ 0)
  have hT_idx : ∀ n ∈ T, ∃ i : ℕ, π i = n := fun n hn ↦
    hsupp ((b.mem_support).mpr (Finset.mem_filter.mp hn).2)
  choose g hg using hT_idx
  let M : ℕ := T.attach.sup (fun u ↦ g u.1 u.2) + 1
  refine ⟨M, fun m hm ↦ ?_⟩
  let A : Finset ℕ := (Finset.range m).image π
  have hTA : T ⊆ A := fun n hn ↦ Finset.mem_image.mpr ⟨g n hn, Finset.mem_range.mpr (by
    have hle : g n hn ≤ T.attach.sup (fun u ↦ g u.1 u.2) :=
      Finset.le_sup (f := fun u : {n // n ∈ T} ↦ g u.1 u.2) (Finset.mem_attach T ⟨n, hn⟩)
    omega), hg n hn⟩
  have hproj_x_zero : b.proj (f.support \ A) x = 0 := by
    rw [b.proj_def]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    obtain ⟨hnS, hnA⟩ := Finset.mem_sdiff.mp hn
    have hcz : b.coord n x = 0 := by
      by_contra hne; exact hnA (hTA (Finset.mem_filter.mpr ⟨hnS, hne⟩))
    rw [hcz, zero_smul]
  have hy_sub : y - b.proj A y = b.proj (f.support \ A) (y - x) := by
    have hy_eq : b.proj f.support y = y := by
      dsimp only [y]; rw [Finsupp.sum, b.proj_def]
      exact Finset.sum_congr rfl fun n hn ↦ by rw [b.coord_sum, ite_eq_left hn]
    have hy_A : b.proj A y = b.proj (f.support ∩ A) y := by
      dsimp only [y]; rw [Finsupp.sum, b.proj_def, b.proj_def]
      have hterm : ∀ n ∈ A, b.coord n (∑ i ∈ f.support, f i • b i) • b n =
          if n ∈ f.support then f n • b n else 0 := fun n _ ↦ by
        rw [b.coord_sum]; split_ifs <;> simp
      have hterm' : ∀ n ∈ f.support ∩ A, b.coord n (∑ i ∈ f.support, f i • b i) • b n =
          f n • b n := fun n hn ↦ by rw [b.coord_sum, ite_eq_left (Finset.mem_inter.mp hn).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_congr rfl hterm', Finset.sum_ite_mem,
        Finset.inter_comm]
    have hsplit : b.proj f.support y = b.proj (f.support \ A) y + b.proj (f.support ∩ A) y := by
      rw [b.proj_def, b.proj_def, b.proj_def, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
        Finset.sdiff_union_inter]
    calc y - b.proj A y = b.proj f.support y - b.proj (f.support ∩ A) y := by rw [hy_eq, hy_A]
      _ = b.proj (f.support \ A) y := by rw [hsplit, add_sub_cancel_right]
      _ = b.proj (f.support \ A) (y - x) := by rw [b.proj_sub, hproj_x_zero, sub_zero]
  have hdecomp : b.proj A x - x = (y - x) + (b.proj A (x - y) - (y - b.proj A y)) := by
    rw [b.proj_sub]; abel
  have hsymm : ‖x - y‖ = ‖y - x‖ := by rw [← neg_sub, hX.norm_neg]
  rw [Real.dist_0_eq_abs, abs_of_nonneg (hX.norm_nonneg _), hdecomp, hy_sub]
  calc ‖(y - x) + (b.proj A (x - y) - b.proj (f.support \ A) (y - x))‖
      ≤ K * (‖y - x‖ + ‖b.proj A (x - y) - b.proj (f.support \ A) (y - x)‖) := hX.norm_add_le _ _
    _ ≤ K * (‖y - x‖ + K * (‖b.proj A (x - y)‖ + ‖b.proj (f.support \ A) (y - x)‖)) := by
        gcongr; rw [sub_eq_add_neg]
        exact (hX.norm_add_le _ _).trans_eq (by rw [hX.norm_neg])
    _ ≤ K * (‖y - x‖ + K * (K_u * ‖x - y‖ + K_u * ‖y - x‖)) := by
        gcongr
        · exact hu_bound A (x - y)
        · exact hu_bound (f.support \ A) (y - x)
    _ = K * (1 + K * (K_u + K_u)) * ‖y - x‖ := by rw [hsymm]; ring
    _ < K * (1 + K * (K_u + K_u)) * (ε / (K * (1 + K * (K_u + K_u)))) :=
        mul_lt_mul_of_pos_left hy_dist hCpos
    _ = ε := mul_div_cancel₀ ε hCpos.ne'

/-- The weighted discrete Lorentz quasi-norm `‖x‖_{\ell_w^q(\mathcal{B}, X)}` in `ℝ≥0∞`:
for `0 < q < ⊤`, `(∑' k : ℕ+, (w k * c^*_{k-1}(x))^q / k)^{1/q}`, and for `q = ⊤`,
`⨆ k : ℕ+, w k * c^*_{k-1}(x)`. -/
noncomputable def lorentzNorm {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (w : ℕ → ℝ) (q : ENNReal) (x : X) : ENNReal :=
  approxClassSemiNorm (fun k ↦ if k = 0 then 0 else b.decreasingCoord hX (k - 1) x) w q

theorem lorentzNorm_def {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (w : ℕ → ℝ) (q : ENNReal) (x : X) :
    b.lorentzNorm hX w q x =
      approxClassSemiNorm (fun k ↦ if k = 0 then 0 else b.decreasingCoord hX (k - 1) x) w q :=
  (rfl)

/-- The weighted discrete Lorentz class `\ell_w^q(\mathcal{B}, X) = {x : X | lorentzNorm x < ⊤}`. -/
noncomputable def lorentzClass {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (w : ℕ → ℝ) (q : ENNReal) : Set X :=
  {x : X | b.lorentzNorm hX w q x < ⊤}

theorem lorentzClass_def {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (w : ℕ → ℝ) (q : ENNReal) :
    b.lorentzClass hX w q = {x : X | b.lorentzNorm hX w q x < ⊤} := (rfl)

@[simp, grind =] theorem mem_lorentzClass_iff {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {w : ℕ → ℝ} {q : ENNReal} {x : X} :
    x ∈ b.lorentzClass hX w q ↔ b.lorentzNorm hX w q x < ⊤ := Iff.rfl

@[simp] theorem lorentzNorm_zero {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (w : ℕ → ℝ) {q : ENNReal} (hq : 0 < q) :
    b.lorentzNorm hX w q 0 = 0 :=
  approxClassSemiNorm_eq_zero_of_forall_eq_zero hq fun k hk ↦ by
    simp [Nat.ne_of_gt hk, b.decreasingCoord_zero_vec hX]

/-- Exact Lorentz quasi-norm of a basis vector `b n`: `‖b n‖_{\ell_w^q} = ofReal (w 1)` whenever
`0 < q`. -/
theorem lorentzNorm_basis {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (w : ℕ → ℝ) {q : ENNReal} (hq : 0 < q) (n : ℕ) :
    b.lorentzNorm hX w q (b n) = ENNReal.ofReal (w 1) := by
  by_cases hqt : q = ⊤
  · subst hqt
    let err : ℕ → ℝ := fun k ↦ if k = 0 then 0 else b.decreasingCoord hX (k - 1) (b n)
    have hzero : ∀ k : ℕ, 1 < k → err k = 0 := fun k hk ↦ by
      simp [err, show k ≠ 0 by omega, b.decreasingCoord_basis hX n (k - 1), show k - 1 ≠ 0 by omega]
    rw [b.lorentzNorm_def, approxClassSemiNorm_top_eq_finset_sup (err := err) (N := 1) hzero]
    simp [err, b.decreasingCoord_basis hX n 0]
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
    by_cases hw1 : 0 ≤ w 1
    · rw [b.lorentzNorm_def, approxClassSemiNorm_of_ne_top _ _ hqt]
      have htsum :
          (∑' k : ℕ+, ENNReal.ofReal
            (w k * (if (k : ℕ) = 0 then 0 else b.decreasingCoord hX ((k : ℕ) - 1) (b n))) ^
              q.toReal / (k : ENNReal)) =
            ENNReal.ofReal (w 1) ^ q.toReal := by
        rw [tsum_eq_single (1 : ℕ+) ?_]
        · simp [b.decreasingCoord_basis hX n 0]
        · intro k hk
          have hk1 : (k : ℕ) ≠ 1 := fun h ↦ hk (Subtype.ext h)
          have hkpos := k.pos
          rw [ite_eq_right (Nat.ne_of_gt hkpos), b.decreasingCoord_basis hX n ((k : ℕ) - 1),
            ite_eq_right (by omega), mul_zero, ENNReal.ofReal_zero,
            ENNReal.zero_rpow_of_pos hr, ENNReal.zero_div]
      rw [htsum, ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
    · have hw1_neg : w 1 ≤ 0 := le_of_not_ge hw1
      rw [ENNReal.ofReal_eq_zero.mpr hw1_neg, b.lorentzNorm_def,
        approxClassSemiNorm_of_ne_top _ _ hqt]
      have hterm0 : (fun k : ℕ+ ↦ ENNReal.ofReal
          (w k * (if (k : ℕ) = 0 then 0 else b.decreasingCoord hX ((k : ℕ) - 1) (b n))) ^
            q.toReal / (k : ENNReal)) = fun _ ↦ 0 := by
        ext k
        by_cases hk1 : (k : ℕ) = 1
        · simp [hk1, b.decreasingCoord_basis hX n 0, ENNReal.ofReal_eq_zero.mpr hw1_neg,
            ENNReal.zero_rpow_of_pos hr]
        · have hkpos := k.pos
          rw [ite_eq_right (by omega), b.decreasingCoord_basis hX n ((k : ℕ) - 1),
            ite_eq_right (by omega), mul_zero, ENNReal.ofReal_zero,
            ENNReal.zero_rpow_of_pos hr, ENNReal.zero_div]
      rw [hterm0, tsum_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr)]

/-- Monotonicity of `lorentzNorm` with respect to pointwise weight domination `w₁ k ≤ C * w₂ k`. -/
theorem lorentzNorm_mono_weight {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {w₁ w₂ : ℕ → ℝ} {C : ℝ} {q : ENNReal} (hq : 0 < q) (hC : 0 ≤ C)
    (hw : ∀ k : ℕ, 1 ≤ k → w₁ k ≤ C * w₂ k) (x : X) :
    b.lorentzNorm hX w₁ q x ≤ ENNReal.ofReal C * b.lorentzNorm hX w₂ q x := by
  have hterm : ∀ k : ℕ+,
      ENNReal.ofReal (w₁ k * b.decreasingCoord hX ((k : ℕ) - 1) x) ≤
        ENNReal.ofReal C * ENNReal.ofReal (w₂ k * b.decreasingCoord hX ((k : ℕ) - 1) x) :=
    fun k ↦ by
      rw [← ENNReal.ofReal_mul hC, ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hw k k.pos) (b.decreasingCoord_nonneg hX _ x))
  by_cases hqt : q = ⊤
  · subst hqt
    simp only [b.lorentzNorm_def, approxClassSemiNorm_top]
    rw [ENNReal.mul_iSup]
    refine iSup_le fun k ↦ ?_
    rw [ite_eq_right (Nat.ne_of_gt k.pos)]
    exact (hterm k).trans (le_iSup_of_le k (mul_le_mul_right (by
      rw [ite_eq_right (Nat.ne_of_gt k.pos)]) _))
  · set r₀ : ℝ := q.toReal
    have hr₀ : 0 < r₀ := ENNReal.toReal_pos hq.ne' hqt
    rw [b.lorentzNorm_def, b.lorentzNorm_def, approxClassSemiNorm_of_ne_top _ _ hqt,
      approxClassSemiNorm_of_ne_top _ _ hqt]
    have hsum :
        (∑' k : ℕ+, ENNReal.ofReal
          (w₁ k * if (k : ℕ) = 0 then 0 else b.decreasingCoord hX ((k : ℕ) - 1) x) ^ r₀ /
            (k : ENNReal)) ≤
        ENNReal.ofReal C ^ r₀ *
          (∑' k : ℕ+, ENNReal.ofReal
            (w₂ k * if (k : ℕ) = 0 then 0 else b.decreasingCoord hX ((k : ℕ) - 1) x) ^ r₀ /
              (k : ENNReal)) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k ↦ ?_
      simp only [Nat.ne_of_gt k.pos, ↓reduceIte]
      have hp := ENNReal.rpow_le_rpow (hterm k) hr₀.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr₀.le] at hp
      rw [← mul_div_assoc]
      exact ENNReal.div_le_div_right hp _
    have hroot := ENNReal.rpow_le_rpow hsum (one_div_pos.mpr hr₀).le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr₀).le,
      ← ENNReal.rpow_mul, mul_one_div_cancel hr₀.ne', ENNReal.rpow_one] at hroot

/-- Separation of points by `lorentzNorm`: whenever `0 < q`, `0 < w 1`, and `0 ≤ w k` for `k ≥ 1`,
`b.lorentzNorm hX w q x = 0 ↔ x = 0` (by totality of `b`). -/
theorem lorentzNorm_eq_zero_iff {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {w : ℕ → ℝ} {q : ENNReal} (hq : 0 < q) (hw1 : 0 < w 1) (hw : ∀ k : ℕ, 1 ≤ k → 0 ≤ w k)
    (x : X) : b.lorentzNorm hX w q x = 0 ↔ x = 0 := by
  refine ⟨fun hz ↦ ?_, fun hx ↦ hx ▸ b.lorentzNorm_zero hX w hq⟩
  have hc0 : b.decreasingCoord hX 0 x = 0 := by
    by_cases hqt : q = ⊤
    · subst hqt
      have hle := ofReal_mul_le_approxClassSemiNorm_top
        (fun k ↦ if k = 0 then 0 else b.decreasingCoord hX (k - 1) x) w le_rfl
      rw [← b.lorentzNorm_def hX, hz, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
      simp only [one_ne_zero, ↓reduceIte, Nat.sub_self] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_right hle hw1) (b.decreasingCoord_nonneg hX 0 x)
    · have hle := approxClassSemiNorm_ge_finset_sum hq hqt hw
        (err := fun k ↦ if k = 0 then 0 else b.decreasingCoord hX (k - 1) x)
        (fun k hk ↦ by simp [Nat.ne_of_gt hk, b.decreasingCoord_nonneg hX]) 1
      rw [← b.lorentzNorm_def hX, hz] at hle
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, one_ne_zero,
        ↓reduceIte, Nat.sub_self] at hle
      rw [← Real.rpow_mul (mul_nonneg hw1.le (b.decreasingCoord_nonneg hX 0 x)),
        mul_one_div_cancel (ENNReal.toReal_pos hq.ne' hqt).ne', Real.rpow_one,
        nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_right hle hw1) (b.decreasingCoord_nonneg hX 0 x)
  exact (b.decreasingCoord_zero_eq_zero_iff hX x).mp hc0

/-- Monotonicity of `leftDemocracy`: `m₁ ≤ m₂ → h_l(m₁) ≤ h_l(m₂)`. -/
theorem leftDemocracy_mono {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : b.leftDemocracy m₁ ≤ b.leftDemocracy m₂ := by
  have hb₁ := b.bddBelow_leftDemocracy_set hX m₁
  rw [b.leftDemocracy_def, b.leftDemocracy_def]
  exact csInf_le_csInf hb₁
    ⟨‖b.indicatorSum (fun _ ↦ 1) (Finset.range m₂)‖, Finset.range m₂, fun _ ↦ 1,
      (Finset.card_range m₂).ge, isUnitSign_const_one.isUnitSignOn _, rfl⟩
    fun _ ⟨A, ε, hcard, hε, hr⟩ ↦ ⟨A, ε, hm.trans hcard, hε, hr⟩

/-- Monotonicity of `rightDemocracy`: `m₁ ≤ m₂ → h_r(m₁) ≤ h_r(m₂)`. -/
theorem rightDemocracy_mono {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : b.rightDemocracy m₁ ≤ b.rightDemocracy m₂ := by
  have hb₂ := b.bddAbove_rightDemocracy_set hX m₂
  rw [b.rightDemocracy_def, b.rightDemocracy_def]
  exact csSup_le_csSup hb₂
    ⟨‖b.indicatorSum (fun _ ↦ 1) ∅‖, ∅, fun _ ↦ 1, Nat.zero_le m₁,
      isUnitSign_const_one.isUnitSignOn _, rfl⟩
    fun _ ⟨A, ε, hcard, hε, hr⟩ ↦ ⟨A, ε, hcard.trans hm, hε, hr⟩

theorem rightDemocracy_nonneg {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (m : ℕ) :
    0 ≤ b.rightDemocracy m := by
  have hb := b.bddAbove_rightDemocracy_set hX m
  rw [b.rightDemocracy_def]
  exact (hX.norm_nonneg (b.indicatorSum (fun _ ↦ 1) ∅)).trans
    (le_csSup hb ⟨∅, fun _ ↦ 1, Nat.zero_le m, isUnitSign_const_one.isUnitSignOn _, rfl⟩)

theorem leftDemocracy_nonneg {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (m : ℕ) :
    0 ≤ b.leftDemocracy m := by
  rw [b.leftDemocracy_def]
  exact le_csInf ⟨‖b.indicatorSum (fun _ ↦ 1) (Finset.range m)‖, Finset.range m, fun _ ↦ 1,
    (Finset.card_range m).ge, isUnitSign_const_one.isUnitSignOn _, rfl⟩
    fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _

/-- Lower bound `h_l(1) ≤ ‖b n‖` for every basis vector `b n`. -/
theorem leftDemocracy_one_le_norm_basis {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (n : ℕ) : b.leftDemocracy 1 ≤ ‖b n‖ := by
  have hb := b.bddBelow_leftDemocracy_set hX 1
  have hind : ‖b n‖ = ‖b.indicatorSum (fun _ ↦ 1) {n}‖ := by simp [indicatorSum_def]
  rw [b.leftDemocracy_def]
  exact csInf_le hb ⟨{n}, fun _ ↦ 1, by simp, isUnitSign_const_one.isUnitSignOn _, hind⟩

/-- Subadditive doubling of `rightDemocracy` in a `p`-Banach space:
`h_r(2 * m) ≤ 2 ^ (1 / p) * h_r(m)` for every `m : ℕ`. -/
theorem rightDemocracy_two_mul_le {K p : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (hp : NormedSpace.IsPSubadditiveNorm X p) (m : ℕ) :
    b.rightDemocracy (2 * m) ≤ (2 : ℝ) ^ (1 / p) * b.rightDemocracy m := by
  classical
  obtain ⟨hp0, _, hnn, hsub⟩ := (NormedSpace.isPSubadditiveNorm_iff X p).mp hp
  have hbm := b.bddAbove_rightDemocracy_set hX m
  rw [b.rightDemocracy_def]
  refine csSup_le ⟨‖b.indicatorSum (fun _ ↦ 1) ∅‖, ∅, fun _ ↦ 1, Nat.zero_le _,
    isUnitSign_const_one.isUnitSignOn _, rfl⟩ ?_
  rintro _ ⟨A, ε, hAcard, hε, rfl⟩
  have hε' := (isUnitSignOn_iff ε A).mp hε
  obtain ⟨A₁, hA₁sub, hA₁card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left A.card m)
  let A₂ : Finset ℕ := A \ A₁
  have hA₁_le : A₁.card ≤ m := hA₁card.trans_le (Nat.min_le_right A.card m)
  have hA₂_le : A₂.card ≤ m := by
    have hcard := Finset.card_sdiff_add_card_eq_card hA₁sub
    dsimp only [A₂]; rw [Nat.min_def] at hA₁card; split_ifs at hA₁card <;> omega
  have hsplit : b.indicatorSum ε A = b.indicatorSum ε A₁ + b.indicatorSum ε A₂ := by
    rw [indicatorSum_def, indicatorSum_def, indicatorSum_def, add_comm, Finset.sum_sdiff hA₁sub]
  have h₁ : ‖b.indicatorSum ε A₁‖ ≤ b.rightDemocracy m := by
    rw [b.rightDemocracy_def]
    exact le_csSup hbm ⟨A₁, ε, hA₁_le, (isUnitSignOn_iff _ _).mpr fun k hk ↦ hε' k (hA₁sub hk), rfl⟩
  have h₂ : ‖b.indicatorSum ε A₂‖ ≤ b.rightDemocracy m := by
    rw [b.rightDemocracy_def]
    exact le_csSup hbm
      ⟨A₂, ε, hA₂_le, (isUnitSignOn_iff _ _).mpr fun k hk ↦ hε' k (Finset.mem_sdiff.mp hk).1, rfl⟩
  have hrm_nn := b.rightDemocracy_nonneg hX m
  have hpow : ‖b.indicatorSum ε A‖ ^ p ≤ 2 * (b.rightDemocracy m) ^ p := by
    rw [hsplit]
    calc ‖b.indicatorSum ε A₁ + b.indicatorSum ε A₂‖ ^ p
        ≤ ‖b.indicatorSum ε A₁‖ ^ p + ‖b.indicatorSum ε A₂‖ ^ p := hsub _ _
      _ ≤ (b.rightDemocracy m) ^ p + (b.rightDemocracy m) ^ p :=
          add_le_add (Real.rpow_le_rpow (hnn _) h₁ hp0.le) (Real.rpow_le_rpow (hnn _) h₂ hp0.le)
      _ = 2 * (b.rightDemocracy m) ^ p := by ring
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hnn _) p) hpow (one_div_pos.mpr hp0).le
  rwa [← Real.rpow_mul (hnn _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow zero_le_two (Real.rpow_nonneg hrm_nn p),
    ← Real.rpow_mul hrm_nn, mul_one_div_cancel hp0.ne', Real.rpow_one] at hroot

end LorentzClass

/-! ### Section 3: Equivalent-norm invariance of `decreasingCoord` and `lorentzNorm` -/

namespace WithRenorm

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X] {N : X → ℝ}

/-- Since `WithRenorm.transferBasis` preserves `coord` identically, `decreasingCoord` is unchanged
under equivalent renormings. -/
theorem decreasingCoord_transferBasis {K K' c₁ c₂ : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (b : MarkushevichBasis 𝕜 X)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlo : ∀ x : X, c₁ * ‖x‖ ≤ N x) (hhi : ∀ x : X, N x ≤ c₂ * ‖x‖)
    (hX' : NormedSpace.IsQuasiNormedSpace 𝕜 (WithRenorm X N) K') (i : ℕ) (x : X) :
    (transferBasis N hX b hc₁ hc₂ hlo hhi).decreasingCoord hX' i (x : WithRenorm X N) =
      b.decreasingCoord hX i x := by
  let b' : MarkushevichBasis 𝕜 (WithRenorm X N) := transferBasis N hX b hc₁ hc₂ hlo hhi
  let x' : WithRenorm X N := x
  change b'.decreasingCoord hX' i x' = b.decreasingCoord hX i x
  obtain ⟨π, hπ⟩ := b.exists_isGreedyOrdering hX x
  have hπ' : b'.IsGreedyOrdering x' π := by
    rw [b'.isGreedyOrdering_iff]
    obtain ⟨hinj, hsupp, hanti⟩ := (b.isGreedyOrdering_iff x π).mp hπ
    exact ⟨hinj, fun n hn ↦ hsupp ((b.mem_support).mpr ((b'.mem_support).mp hn)), hanti⟩
  rw [b'.decreasingCoord_eq_of_isGreedyOrdering hX' hπ' i,
    b.decreasingCoord_eq_of_isGreedyOrdering hX hπ i]
  rfl

/-- Since `decreasingCoord` is invariant under `WithRenorm.transferBasis`, `lorentzNorm` with a
fixed weight sequence `w` is identically equal on `X` and `WithRenorm X N`. -/
theorem lorentzNorm_transferBasis {K K' c₁ c₂ : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (b : MarkushevichBasis 𝕜 X)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlo : ∀ x : X, c₁ * ‖x‖ ≤ N x) (hhi : ∀ x : X, N x ≤ c₂ * ‖x‖)
    (hX' : NormedSpace.IsQuasiNormedSpace 𝕜 (WithRenorm X N) K')
    (w : ℕ → ℝ) (q : ENNReal) (x : X) :
    (transferBasis N hX b hc₁ hc₂ hlo hhi).lorentzNorm hX' w q (x : WithRenorm X N) =
      b.lorentzNorm hX w q x := by
  let b' : MarkushevichBasis 𝕜 (WithRenorm X N) := transferBasis N hX b hc₁ hc₂ hlo hhi
  let x' : WithRenorm X N := x
  change b'.lorentzNorm hX' w q x' = b.lorentzNorm hX w q x
  rw [b'.lorentzNorm_def, b.lorentzNorm_def]
  exact approxClassSemiNorm_congr
    (fun k hk ↦ by
      simp only [Nat.ne_of_gt hk, ↓reduceIte]
      exact decreasingCoord_transferBasis hX b hc₁ hc₂ hlo hhi hX' (k - 1) x)
    (fun _ _ ↦ rfl)

end WithRenorm

end MarkushevichBasis

end GreedyBasis

/-! ### Section 4: Concrete evaluation witnesses on `C₀(ℕ, ℝ)` -/

namespace ZeroAtInftyContinuousMap

/-- On `C₀(ℕ, ℝ)`, the left democracy function of `markushevichBasis` equals `1` for every
`m ≥ 1`. -/
theorem markushevichBasis_leftDemocracy_eq_one {m : ℕ} (hm : 1 ≤ m) :
    markushevichBasis.leftDemocracy m = 1 := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ C₀(ℕ, ℝ)
  have hind : ∀ {A : Finset ℕ} {ε : ℕ → ℝ}, A.Nonempty → GreedyBasis.IsUnitSignOn ε A →
      ‖markushevichBasis.indicatorSum ε A‖ = 1 := fun {A} {ε} hAne hε ↦ by
    have hε' := (GreedyBasis.isUnitSignOn_iff ε A).mp hε
    refine le_antisymm ((norm_le zero_le_one).2 fun i ↦ ?_) ?_
    · rw [GreedyBasis.MarkushevichBasis.indicatorSum_def, coe_sum, Finset.sum_apply]
      have hterm : ∀ n ∈ A, (ε n • markushevichBasis n) i = if n = i then ε n else 0 :=
        fun n _ ↦ by
          rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, markushevichBasis_apply, single_apply]
          by_cases h : n = i
          · subst h; simp
          · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hi
      · exact (hε' i hi).le
      · simp
    · obtain ⟨a, ha⟩ := hAne
      calc (1 : ℝ) = ‖ε a‖ := (hε' a ha).symm
        _ = ‖markushevichBasis.indicatorSum ε A a‖ := by
            rw [GreedyBasis.MarkushevichBasis.indicatorSum_def, coe_sum, Finset.sum_apply]
            have hterm : ∀ n ∈ A, (ε n • markushevichBasis n) a = if n = a then ε n else 0 :=
              fun n _ ↦ by
                rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, markushevichBasis_apply,
                  single_apply]
                by_cases h : n = a
                · subst h; simp
                · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left ha]
        _ ≤ ‖markushevichBasis.indicatorSum ε A‖ := norm_coe_le_norm _ a
  refine le_antisymm ?_ ?_
  · have hmem : markushevichBasis.leftDemocracy m ≤
        ‖markushevichBasis.indicatorSum (fun _ ↦ 1) (Finset.range m)‖ := by
      rw [GreedyBasis.MarkushevichBasis.leftDemocracy_def]
      exact csInf_le (markushevichBasis.bddBelow_leftDemocracy_set hX m)
        ⟨Finset.range m, fun _ ↦ 1, (Finset.card_range m).ge,
          GreedyBasis.isUnitSign_const_one.isUnitSignOn _, rfl⟩
    rwa [hind (Finset.nonempty_range_iff.mpr (by omega))
      (GreedyBasis.isUnitSign_const_one.isUnitSignOn _)] at hmem
  · rw [GreedyBasis.MarkushevichBasis.leftDemocracy_def]
    refine le_csInf ⟨‖markushevichBasis.indicatorSum (fun _ ↦ 1) (Finset.range m)‖,
      Finset.range m, fun _ ↦ 1, (Finset.card_range m).ge,
      GreedyBasis.isUnitSign_const_one.isUnitSignOn _, rfl⟩ ?_
    rintro _ ⟨A, ε, hcard, hε, rfl⟩
    exact (hind (Finset.card_pos.mp (by omega)) hε).ge

/-- On `C₀(ℕ, ℝ)`, the right democracy function of `markushevichBasis` equals `1` for every
`m ≥ 1`. -/
theorem markushevichBasis_rightDemocracy_eq_one {m : ℕ} (hm : 1 ≤ m) :
    markushevichBasis.rightDemocracy m = 1 := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ C₀(ℕ, ℝ)
  refine le_antisymm ?_ ?_
  · rw [GreedyBasis.MarkushevichBasis.rightDemocracy_def]
    refine csSup_le ⟨0, ∅, fun _ ↦ 1, Nat.zero_le m,
      GreedyBasis.isUnitSign_const_one.isUnitSignOn _, by simp⟩ ?_
    rintro _ ⟨A, ε, _, hε, rfl⟩
    have hε' := (GreedyBasis.isUnitSignOn_iff ε A).mp hε
    refine (norm_le zero_le_one).2 fun i ↦ ?_
    rw [GreedyBasis.MarkushevichBasis.indicatorSum_def, coe_sum, Finset.sum_apply]
    have hterm : ∀ n ∈ A, (ε n • markushevichBasis n) i = if n = i then ε n else 0 := fun n _ ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, markushevichBasis_apply, single_apply]
      by_cases h : n = i
      · subst h; simp
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hi
    · exact (hε' i hi).le
    · simp
  · calc (1 : ℝ) = markushevichBasis.leftDemocracy m :=
          (markushevichBasis_leftDemocracy_eq_one hm).symm
      _ ≤ ‖markushevichBasis.indicatorSum (fun _ ↦ 1) (Finset.range m)‖ := by
          rw [GreedyBasis.MarkushevichBasis.leftDemocracy_def]
          exact csInf_le (markushevichBasis.bddBelow_leftDemocracy_set hX m)
            ⟨Finset.range m, fun _ ↦ 1, (Finset.card_range m).ge,
              GreedyBasis.isUnitSign_const_one.isUnitSignOn _, rfl⟩
      _ ≤ markushevichBasis.rightDemocracy m := by
          rw [GreedyBasis.MarkushevichBasis.rightDemocracy_def]
          exact le_csSup (markushevichBasis.bddAbove_rightDemocracy_set hX m)
            ⟨Finset.range m, fun _ ↦ 1, (Finset.card_range m).le,
              GreedyBasis.isUnitSign_const_one.isUnitSignOn _, rfl⟩

/-- Concrete evaluation of `decreasingCoord` on basis vectors in `C₀(ℕ, ℝ)`. -/
theorem markushevichBasis_decreasingCoord_basis (n i : ℕ) :
    markushevichBasis.decreasingCoord
      (NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ C₀(ℕ, ℝ)) i (markushevichBasis n) =
      if i = 0 then 1 else 0 :=
  markushevichBasis.decreasingCoord_basis _ n i

/-- Concrete evaluation of `lorentzNorm` on basis vectors in `C₀(ℕ, ℝ)`. -/
theorem markushevichBasis_lorentzNorm_basis (w : ℕ → ℝ) {q : ENNReal} (hq : 0 < q) (n : ℕ) :
    markushevichBasis.lorentzNorm
      (NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ C₀(ℕ, ℝ)) w q (markushevichBasis n) =
      ENNReal.ofReal (w 1) :=
  markushevichBasis.lorentzNorm_basis _ w hq n

end ZeroAtInftyContinuousMap
