module

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.Optimization.BoxProjection.Basic
public import PaperLib.Optimization.GameTheory.RegularizedMatrixGame

/-!
# Truncated Probability Simplices, Euclidean Clipping, and Uniform Mixing

Geometry and projection theory for the lower-bounded (truncated) probability simplex
`Δ_δ = {u : ι → ℝ | (∀ i, δ ≤ u i) ∧ ∑ i, u i = 1}` over a finite index type `ι`, proved
under standard Lean axioms on top of `BoxProjection.boxSimplexProj`,
`ProbabilityTheory.IsProbDist`, `GameTheory.l1NormVec`, and `Convexity.truncatedSimplex`.

## Main declarations

- `BoxProjection.truncatedSimplexSet`, `BoxProjection.truncatedSimplexSet_zero_eq_isProbDist`,
  `BoxProjection.truncatedSimplexSet_eq_truncatedSimplex_of_pos`,
  `BoxProjection.truncatedSimplexSet_subset_isProbDist`,
  `BoxProjection.truncatedSimplexSet_nonempty_iff`, `BoxProjection.convex_truncatedSimplexSet`,
  `BoxProjection.isClosed_truncatedSimplexSet`, `BoxProjection.isCompact_truncatedSimplexSet`,
  `BoxProjection.uniform_mem_truncatedSimplexSet`: truncated probability simplex geometry.
- `BoxProjection.truncatedSimplexClip`, `BoxProjection.truncatedSimplexClip_mem`,
  `BoxProjection.isProbDist_truncatedSimplexClip`, `BoxProjection.le_truncatedSimplexClip`,
  `BoxProjection.truncatedSimplexClip_eq_self`,
  `BoxProjection.truncatedSimplexClip_zero_of_isProbDist`,
  `BoxProjection.isMinOn_sum_sq_truncatedSimplexClip`,
  `BoxProjection.sum_sq_truncatedSimplexClip_sub_le`,
  `BoxProjection.continuous_truncatedSimplexClip`,
  `BoxProjection.l1NormVec_truncatedSimplexClip_sub_le`,
  `BoxProjection.tendsto_truncatedSimplexClip`: Euclidean clipping projection, quadratic
  optimality, non-expansiveness, `ℓ¹`-perturbation bound, and joint continuity in `(δ, u)`.
- `BoxProjection.uniformMix`, `BoxProjection.uniformMix_zero`, `BoxProjection.uniformMix_one`,
  `BoxProjection.isProbDist_uniformMix`, `BoxProjection.le_uniformMix`,
  `BoxProjection.uniformMix_mem_truncatedSimplexSet`,
  `BoxProjection.l1NormVec_uniformMix_sub_le`, `BoxProjection.continuous_uniformMix`:
  uniform-mixing (`ε`-greedy) operator on probability simplices.
- `BoxProjection.truncatedSimplexClip_fin2_witness`,
  `BoxProjection.truncatedSimplexClip_fin3_witness`, `BoxProjection.uniformMix_fin2_witness`,
  `BoxProjection.truncatedSimplexSet_fin2_empty`: non-degenerate `Fin 2` and `Fin 3` witnesses.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace BoxProjection

section TruncatedSimplexSet

/-- The `δ`-truncated probability simplex `{u : ι → ℝ | (∀ i, δ ≤ u i) ∧ ∑ i, u i = 1}`. -/
def truncatedSimplexSet (ι : Type*) [Fintype ι] (δ : ℝ) : Set (ι → ℝ) :=
  {u : ι → ℝ | (∀ i, δ ≤ u i) ∧ ∑ i, u i = 1}

theorem truncatedSimplexSet_def (ι : Type*) [Fintype ι] (δ : ℝ) :
    truncatedSimplexSet ι δ = {u : ι → ℝ | (∀ i, δ ≤ u i) ∧ ∑ i, u i = 1} := rfl

variable {ι : Type*} [Fintype ι]

@[simp, grind =]
theorem mem_truncatedSimplexSet_iff {δ : ℝ} {u : ι → ℝ} :
    u ∈ truncatedSimplexSet ι δ ↔ (∀ i, δ ≤ u i) ∧ ∑ i, u i = 1 := Iff.rfl

/-- At `δ = 0`, `truncatedSimplexSet ι 0` coincides with the probability simplex
`{u | ProbabilityTheory.IsProbDist u}`. -/
theorem truncatedSimplexSet_zero_eq_isProbDist :
    truncatedSimplexSet ι 0 = {u : ι → ℝ | ProbabilityTheory.IsProbDist u} := by
  ext u
  simp [ProbabilityTheory.isProbDist_iff]

/-- For `0 < δ`, `truncatedSimplexSet ι δ` coincides with `Convexity.truncatedSimplex ι δ`. -/
theorem truncatedSimplexSet_eq_truncatedSimplex_of_pos {δ : ℝ} (hδ : 0 < δ) :
    truncatedSimplexSet ι δ = Convexity.truncatedSimplex ι δ := by
  ext u
  simp only [mem_truncatedSimplexSet_iff, Convexity.mem_truncatedSimplex_iff,
    Convexity.mem_openSimplex_iff]
  exact ⟨fun ⟨hlo, hsum⟩ ↦ ⟨⟨fun i ↦ hδ.trans_le (hlo i), hsum⟩, hlo⟩,
    fun ⟨⟨_, hsum⟩, hlo⟩ ↦ ⟨hlo, hsum⟩⟩

/-- Every element of `truncatedSimplexSet ι δ` with `0 ≤ δ` is a probability distribution. -/
theorem truncatedSimplexSet_subset_isProbDist {δ : ℝ} (hδ : 0 ≤ δ) :
    truncatedSimplexSet ι δ ⊆ {u : ι → ℝ | ProbabilityTheory.IsProbDist u} := by
  intro u hu
  rw [mem_ofPred_eq, ProbabilityTheory.isProbDist_iff]
  exact ⟨fun i ↦ hδ.trans (hu.1 i), hu.2⟩

/-- The uniform distribution lies in `truncatedSimplexSet ι δ` whenever
`δ ≤ (Fintype.card ι : ℝ)⁻¹`. -/
theorem uniform_mem_truncatedSimplexSet [Nonempty ι] {δ : ℝ}
    (hδ : δ ≤ (Fintype.card ι : ℝ)⁻¹) :
    (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) ∈ truncatedSimplexSet ι δ :=
  ⟨fun _ ↦ hδ, (GameTheory.isProbDist_uniform (A := ι)).sum_eq_one⟩

/-- Nonemptiness characterization of `truncatedSimplexSet ι δ`. -/
theorem truncatedSimplexSet_nonempty_iff {δ : ℝ} :
    (truncatedSimplexSet ι δ).Nonempty ↔ Nonempty ι ∧ δ ≤ (Fintype.card ι : ℝ)⁻¹ := by
  constructor
  · rintro ⟨u, hlo, hsum⟩
    have hne : Nonempty ι := by
      by_contra h
      have : IsEmpty ι := not_nonempty_iff.mp h
      simp at hsum
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hmul : (Fintype.card ι : ℝ) * δ ≤ 1 := by
      calc (Fintype.card ι : ℝ) * δ = ∑ _i : ι, δ := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i, u i := Finset.sum_le_sum fun i _ ↦ hlo i
        _ = 1 := hsum
    exact ⟨hne, by
      rw [inv_eq_one_div, le_div_iff₀ hcard_pos]
      linarith⟩
  · rintro ⟨hne, hδ⟩
    exact ⟨_, uniform_mem_truncatedSimplexSet hδ⟩

/-- Convexity of `truncatedSimplexSet ι δ` in `ι → ℝ`. -/
theorem convex_truncatedSimplexSet (δ : ℝ) : Convex ℝ (truncatedSimplexSet ι δ) := by
  intro u hu v hv a b ha hb hab
  simp only [mem_truncatedSimplexSet_iff] at hu hv ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hδ : a * δ + b * δ = δ := by rw [← add_mul, hab, one_mul]
    nlinarith [hu.1 i, hv.1 i]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hu.2, hv.2]
    rw [← add_mul, hab, one_mul]

/-- Closedness of `truncatedSimplexSet ι δ` in `ι → ℝ`. -/
theorem isClosed_truncatedSimplexSet (δ : ℝ) : IsClosed (truncatedSimplexSet ι δ) := by
  have heq : truncatedSimplexSet ι δ =
      (⋂ i : ι, {u : ι → ℝ | δ ≤ u i}) ∩ {u : ι → ℝ | ∑ i, u i = 1} := by
    ext u
    simp
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)

/-- Compactness of `truncatedSimplexSet ι δ` in `ι → ℝ` for every threshold `δ : ℝ`. -/
theorem isCompact_truncatedSimplexSet (δ : ℝ) : IsCompact (truncatedSimplexSet ι δ) := by
  let M : ℝ := 1 - ((Fintype.card ι - 1 : ℕ) : ℝ) * δ
  have hsub : truncatedSimplexSet ι δ ⊆ Set.univ.pi fun _ : ι ↦ Icc δ M := by
    intro u hu i _
    refine ⟨hu.1 i, ?_⟩
    classical
    have hsplit : u i + ∑ j ∈ Finset.univ.erase i, u j = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hu.2]
    have herase : ((Fintype.card ι - 1 : ℕ) : ℝ) * δ ≤ ∑ j ∈ Finset.univ.erase i, u j := by
      calc ((Fintype.card ι - 1 : ℕ) : ℝ) * δ
          = ∑ _j ∈ Finset.univ.erase i, δ := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ.erase i, u j := Finset.sum_le_sum fun j _ ↦ hu.1 j
    dsimp only [M]
    linarith
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_truncatedSimplexSet δ) hsub

end TruncatedSimplexSet

section TruncatedSimplexClip

variable {ι : Type*} [Fintype ι]

/-- Euclidean projection (clipping) onto the `δ`-truncated probability simplex via
`BoxProjection.boxSimplexProj`. -/
noncomputable def truncatedSimplexClip (δ : ℝ) (u : ι → ℝ) : ι → ℝ :=
  fun i ↦ boxSimplexProj (fun _ ↦ δ) (fun _ ↦ 1) 1 (WithLp.toLp 2 u) i

theorem truncatedSimplexClip_def (δ : ℝ) (u : ι → ℝ) :
    truncatedSimplexClip δ u =
      fun i ↦ boxSimplexProj (fun _ ↦ δ) (fun _ ↦ 1) 1 (WithLp.toLp 2 u) i := rfl

@[simp, grind =]
theorem truncatedSimplexClip_apply (δ : ℝ) (u : ι → ℝ) (i : ι) :
    truncatedSimplexClip δ u i =
      boxSimplexProj (fun _ ↦ δ) (fun _ ↦ 1) 1 (WithLp.toLp 2 u) i := rfl

private lemma mem_boxSimplexSet_toLp_iff {δ : ℝ} (hδ0 : 0 ≤ δ) {u : ι → ℝ} :
    WithLp.toLp 2 u ∈ boxSimplexSet (fun _ : ι ↦ δ) (fun _ ↦ 1) 1 ↔
      u ∈ truncatedSimplexSet ι δ := by
  simp only [mem_boxSimplexSet_iff, isBoxSimplexFeasible_iff, mem_truncatedSimplexSet_iff]
  constructor
  · rintro ⟨hlu, hsum⟩
    exact ⟨fun i ↦ (hlu i).1, hsum⟩
  · rintro ⟨hlo, hsum⟩
    have hprob : ProbabilityTheory.IsProbDist u :=
      truncatedSimplexSet_subset_isProbDist hδ0 ⟨hlo, hsum⟩
    exact ⟨fun i ↦ ⟨hlo i, hprob.le_one i⟩, hsum⟩

private lemma boxSimplexSet_truncated_nonempty [Nonempty ι] {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ (Fintype.card ι : ℝ)⁻¹) :
    (boxSimplexSet (fun _ : ι ↦ δ) (fun _ ↦ 1) 1).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹),
    (mem_boxSimplexSet_toLp_iff hδ0).mpr (uniform_mem_truncatedSimplexSet hδ)⟩

private lemma toLp_truncatedSimplexClip (δ : ℝ) (u : ι → ℝ) :
    WithLp.toLp 2 (truncatedSimplexClip δ u) =
      boxSimplexProj (fun _ ↦ δ) (fun _ ↦ 1) 1 (WithLp.toLp 2 u) := rfl

/-- Membership of `truncatedSimplexClip δ u` in `truncatedSimplexSet ι δ`. -/
theorem truncatedSimplexClip_mem [Nonempty ι] {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (Fintype.card ι : ℝ)⁻¹) (u : ι → ℝ) :
    truncatedSimplexClip δ u ∈ truncatedSimplexSet ι δ :=
  (mem_boxSimplexSet_toLp_iff hδ0).mp <|
    boxSimplexProj_mem (boxSimplexSet_truncated_nonempty hδ0 hδ) (WithLp.toLp 2 u)

/-- `truncatedSimplexClip δ u` is a probability distribution whenever
`0 ≤ δ ≤ (Fintype.card ι : ℝ)⁻¹`. -/
theorem isProbDist_truncatedSimplexClip [Nonempty ι] {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (Fintype.card ι : ℝ)⁻¹) (u : ι → ℝ) :
    ProbabilityTheory.IsProbDist (truncatedSimplexClip δ u) :=
  truncatedSimplexSet_subset_isProbDist hδ0 (truncatedSimplexClip_mem hδ0 hδ u)

/-- Coordinate lower bound `δ ≤ truncatedSimplexClip δ u i`. -/
theorem le_truncatedSimplexClip [Nonempty ι] {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (Fintype.card ι : ℝ)⁻¹) (u : ι → ℝ) (i : ι) :
    δ ≤ truncatedSimplexClip δ u i :=
  (truncatedSimplexClip_mem hδ0 hδ u).1 i

/-- `truncatedSimplexClip δ` fixes every point already in `truncatedSimplexSet ι δ`. -/
theorem truncatedSimplexClip_eq_self {δ : ℝ} (hδ0 : 0 ≤ δ) {u : ι → ℝ}
    (hu : u ∈ truncatedSimplexSet ι δ) : truncatedSimplexClip δ u = u := by
  have hmem : WithLp.toLp 2 u ∈ boxSimplexSet (fun _ : ι ↦ δ) (fun _ ↦ 1) 1 :=
    (mem_boxSimplexSet_toLp_iff hδ0).mpr hu
  funext i
  rw [truncatedSimplexClip_apply, boxSimplexProj_eq_self hmem]

/-- At `δ = 0`, `truncatedSimplexClip 0` fixes every probability distribution. -/
theorem truncatedSimplexClip_zero_of_isProbDist {u : ι → ℝ}
    (hu : ProbabilityTheory.IsProbDist u) : truncatedSimplexClip 0 u = u :=
  truncatedSimplexClip_eq_self le_rfl (by simpa [truncatedSimplexSet_zero_eq_isProbDist] using hu)

/-- `truncatedSimplexClip δ u` minimizes squared Euclidean distance to `u` over
`truncatedSimplexSet ι δ`. -/
theorem isMinOn_sum_sq_truncatedSimplexClip [Nonempty ι] {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (Fintype.card ι : ℝ)⁻¹) (u : ι → ℝ) :
    IsMinOn (fun v ↦ ∑ i, (v i - u i) ^ 2) (truncatedSimplexSet ι δ)
      (truncatedSimplexClip δ u) := by
  intro v hv
  have hne := boxSimplexSet_truncated_nonempty hδ0 hδ
  have hle := half_norm_boxSimplexProj_sub_sq_le hne (WithLp.toLp 2 u)
    ((mem_boxSimplexSet_toLp_iff hδ0).mpr hv)
  have hsq : ‖boxSimplexProj (fun _ ↦ δ) (fun _ ↦ 1) 1 (WithLp.toLp 2 u) - WithLp.toLp 2 u‖ ^ 2 ≤
      ‖WithLp.toLp 2 v - WithLp.toLp 2 u‖ ^ 2 := by linarith
  simpa [EuclideanSpace.real_norm_sq_eq, truncatedSimplexClip_apply] using hsq

/-- Squared Euclidean `1`-Lipschitz non-expansiveness of `truncatedSimplexClip δ`. -/
theorem sum_sq_truncatedSimplexClip_sub_le [Nonempty ι] {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (Fintype.card ι : ℝ)⁻¹) (u v : ι → ℝ) :
    ∑ i, (truncatedSimplexClip δ u i - truncatedSimplexClip δ v i) ^ 2 ≤
      ∑ i, (u i - v i) ^ 2 := by
  have hne := boxSimplexSet_truncated_nonempty hδ0 hδ
  have hsq := norm_boxSimplexProj_sub_sq_le hne (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  simpa [EuclideanSpace.real_norm_sq_eq, truncatedSimplexClip_apply] using hsq

/-- Continuity of `truncatedSimplexClip δ : (ι → ℝ) → (ι → ℝ)`. -/
theorem continuous_truncatedSimplexClip [Nonempty ι] {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (Fintype.card ι : ℝ)⁻¹) : Continuous (truncatedSimplexClip (ι := ι) δ) := by
  have hne := boxSimplexSet_truncated_nonempty hδ0 hδ
  exact continuous_pi fun i ↦
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp <|
      (continuous_boxSimplexProj hne).comp (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))

/-- `ℓ¹`-perturbation bound for truncated-simplex clipping on a probability distribution `u`:
`l1NormVec (truncatedSimplexClip δ u - u) ≤ 2 * |ι| * δ`. -/
theorem l1NormVec_truncatedSimplexClip_sub_le [Nonempty ι] {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (Fintype.card ι : ℝ)⁻¹) {u : ι → ℝ} (hu : ProbabilityTheory.IsProbDist u) :
    GameTheory.l1NormVec (truncatedSimplexClip δ u - u) ≤ 2 * (Fintype.card ι : ℝ) * δ := by
  set p : ι → ℝ := truncatedSimplexClip δ u
  set lam : ℝ := waterFillDualRoot (fun _ : ι ↦ δ) (fun _ ↦ 1) (WithLp.toLp 2 u) 1
  have hp_mem : p ∈ truncatedSimplexSet ι δ := truncatedSimplexClip_mem hδ0 hδ u
  have hcard_pos : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  rcases lt_or_ge lam 0 with hlam | hlam
  · have hle : ∀ i, u i ≤ p i := fun i ↦ by
      have h1 : u i ≤ min 1 (u i - lam) := le_min (hu.le_one i) (by linarith)
      exact h1.trans (le_max_right δ _)
    have heq : ∀ i ∈ (Finset.univ : Finset ι), u i = p i :=
      (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp (by rw [hu.sum_eq_one, hp_mem.2])
    have hpu : p = u := funext fun i ↦ (heq i (Finset.mem_univ i)).symm
    rw [hpu, sub_self, GameTheory.l1NormVec_zero]
    positivity
  · have hpi : ∀ i, p i = max δ (u i - lam) := fun i ↦ by
      have hle1 : u i - lam ≤ 1 := by linarith [hu.le_one i]
      simp only [p, truncatedSimplexClip_apply, boxSimplexProj_apply, lam, min_eq_right hle1]
    have hpos_le : ∀ i, max (p i - u i) 0 ≤ δ := fun i ↦ by
      rw [hpi i]
      refine max_le ?_ hδ0
      have h1 : δ - u i ≤ δ := by linarith [hu.nonneg i]
      have h2 : u i - lam - u i ≤ δ := by linarith
      rcases le_total δ (u i - lam) with h | h
      · rw [max_eq_right h]; exact h2
      · rw [max_eq_left h]; exact h1
    have habs_id : ∀ x : ℝ, |x| = 2 * max x 0 - x := fun x ↦ by
      rcases le_total x 0 with hx | hx
      · rw [abs_of_nonpos hx, max_eq_right hx]; ring
      · rw [abs_of_nonneg hx, max_eq_left hx]; ring
    have hsum_diff : ∑ i, (p i - u i) = 0 := by
      rw [Finset.sum_sub_distrib, hp_mem.2, hu.sum_eq_one, sub_self]
    calc GameTheory.l1NormVec (p - u)
        = ∑ i, |p i - u i| := GameTheory.l1NormVec_apply (p - u)
      _ = ∑ i, (2 * max (p i - u i) 0 - (p i - u i)) :=
            Finset.sum_congr rfl fun i _ ↦ habs_id (p i - u i)
      _ = 2 * (∑ i, max (p i - u i) 0) - ∑ i, (p i - u i) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 2 * ∑ i, max (p i - u i) 0 := by rw [hsum_diff, sub_zero]
      _ ≤ 2 * ∑ _i : ι, δ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpos_le i) (by norm_num)
      _ = 2 * (Fintype.card ι : ℝ) * δ := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma tendsto_truncatedSimplexClip_fixed [Nonempty ι] {δ : ℕ → ℝ} {δ₀ : ℝ}
    (hδ : ∀ n, 0 ≤ δ n ∧ δ n ≤ (Fintype.card ι : ℝ)⁻¹)
    (hδ₀ : 0 ≤ δ₀ ∧ δ₀ ≤ (Fintype.card ι : ℝ)⁻¹)
    (hδ_lim : Tendsto δ atTop (𝓝 δ₀)) (u₀ : ι → ℝ) :
    Tendsto (fun n ↦ truncatedSimplexClip (δ n) u₀) atTop
      (𝓝 (truncatedSimplexClip δ₀ u₀)) := by
  let w : ℕ → ι → ℝ := fun n ↦ truncatedSimplexClip (δ n) u₀
  let v₀ : ι → ℝ := truncatedSimplexClip δ₀ u₀
  have hmemK : ∀ n, w n ∈ {p : ι → ℝ | ProbabilityTheory.IsProbDist p} :=
    fun n ↦ isProbDist_truncatedSimplexClip (hδ n).1 (hδ n).2 u₀
  refine GameTheory.isCompact_isProbDist.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall hmemK) fun y _ hy_cl ↦ ?_
  let l : Filter ℕ := atTop ⊓ comap w (𝓝 y)
  have hl_ne : l.NeBot :=
    (show (map w l).NeBot by
      dsimp only [l]; rw [inf_comm, Filter.push_pull']; exact hy_cl.neBot).of_map
  have hl_w : Tendsto w l (𝓝 y) := tendsto_comap.mono_left inf_le_right
  have hl_δ : Tendsto δ l (𝓝 δ₀) := hδ_lim.mono_left inf_le_left
  have hy_mem : y ∈ truncatedSimplexSet ι δ₀ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto hl_δ ((continuous_apply i).continuousAt.tendsto.comp hl_w)
        (Eventually.of_forall fun n ↦ le_truncatedSimplexClip (hδ n).1 (hδ n).2 u₀ i)
    · have hsum_tend : Tendsto (fun n ↦ ∑ i, w n i) l (𝓝 (∑ i, y i)) :=
        tendsto_finsetSum _ fun i _ ↦ (continuous_apply i).continuousAt.tendsto.comp hl_w
      have hsum_const : Tendsto (fun n ↦ ∑ i, w n i) l (𝓝 (1 : ℝ)) := by
        have heq : (fun n ↦ ∑ i, w n i) = fun _ ↦ (1 : ℝ) :=
          funext fun n ↦ (truncatedSimplexClip_mem (hδ n).1 (hδ n).2 u₀).2
        rw [heq]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hsum_tend hsum_const
  rcases eq_or_lt_of_le hδ₀.2 with htop | hlt
  · have hunif : ∀ z ∈ truncatedSimplexSet ι δ₀, z = fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹ := by
      intro z hz
      have hsum_unif : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = ∑ i, z i := by
        rw [hz.2, (GameTheory.isProbDist_uniform (A := ι)).sum_eq_one]
      have heq := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ htop ▸ hz.1 i).mp hsum_unif
      exact funext fun i ↦ (heq i (Finset.mem_univ i)).symm
    exact (hunif y hy_mem).trans (hunif v₀ (truncatedSimplexClip_mem hδ₀.1 hδ₀.2 u₀)).symm
  · set c : ℝ := (Fintype.card ι : ℝ)⁻¹
    have hc_pos : 0 < c - δ₀ := sub_pos.mpr hlt
    let t : ℕ → ℝ := fun n ↦ max 0 ((δ n - δ₀) / (c - δ₀))
    let z : ℕ → ι → ℝ := fun n i ↦ (1 - t n) * v₀ i + t n * c
    have hv₀_mem : v₀ ∈ truncatedSimplexSet ι δ₀ := truncatedSimplexClip_mem hδ₀.1 hδ₀.2 u₀
    have hz_mem : ∀ n, z n ∈ truncatedSimplexSet ι (δ n) := fun n ↦ by
      have ht0 : 0 ≤ t n := le_max_left _ _
      have ht1 : t n ≤ 1 := max_le zero_le_one
        ((div_le_one hc_pos).mpr (sub_le_sub_right (hδ n).2 δ₀))
      have h1mt : 0 ≤ 1 - t n := sub_nonneg.mpr ht1
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hv_lo : δ₀ ≤ v₀ i := hv₀_mem.1 i
        have hstep1 : (1 - t n) * δ₀ + t n * c ≤ z n i := by
          dsimp only [z]
          nlinarith
        have hstep2 : δ n - δ₀ ≤ t n * (c - δ₀) := by
          have hdiv : (δ n - δ₀) / (c - δ₀) ≤ t n := le_max_right _ _
          have := mul_le_mul_of_nonneg_right hdiv hc_pos.le
          rwa [div_mul_cancel₀ _ hc_pos.ne'] at this
        linarith
      · dsimp only [z]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv₀_mem.2, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        have hcc : (Fintype.card ι : ℝ) * c = 1 :=
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        have : (Fintype.card ι : ℝ) * (t n * c) = t n * ((Fintype.card ι : ℝ) * c) := by ring
        rw [this, hcc]
        ring
    have ht_lim : Tendsto t l (𝓝 (0 : ℝ)) := by
      have hq : Tendsto (fun n ↦ (δ n - δ₀) / (c - δ₀)) l (𝓝 ((δ₀ - δ₀) / (c - δ₀))) :=
        (hl_δ.sub_const δ₀).div_const (c - δ₀)
      simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := l)).max hq
    have hz_lim : Tendsto z l (𝓝 v₀) := by
      rw [tendsto_pi_nhds]
      intro i
      have h1 : Tendsto (fun n ↦ (1 - t n) * v₀ i + t n * c) l
          (𝓝 ((1 - 0) * v₀ i + 0 * c)) :=
        ((tendsto_const_nhds.sub ht_lim).mul_const (v₀ i)).add (ht_lim.mul_const c)
      simpa using h1
    have hsq_le : ∀ n, ∑ i, (w n i - u₀ i) ^ 2 ≤ ∑ i, (z n i - u₀ i) ^ 2 := fun n ↦
      isMinOn_sum_sq_truncatedSimplexClip (hδ n).1 (hδ n).2 u₀ (hz_mem n)
    have hlim_w : Tendsto (fun n ↦ ∑ i, (w n i - u₀ i) ^ 2) l (𝓝 (∑ i, (y i - u₀ i) ^ 2)) :=
      tendsto_finsetSum _ fun i _ ↦
        (((continuous_apply i).continuousAt.tendsto.comp hl_w).sub_const (u₀ i)).pow 2
    have hlim_z : Tendsto (fun n ↦ ∑ i, (z n i - u₀ i) ^ 2) l (𝓝 (∑ i, (v₀ i - u₀ i) ^ 2)) :=
      tendsto_finsetSum _ fun i _ ↦
        (((continuous_apply i).continuousAt.tendsto.comp hz_lim).sub_const (u₀ i)).pow 2
    have hsq_lim : ∑ i, (y i - u₀ i) ^ 2 ≤ ∑ i, (v₀ i - u₀ i) ^ 2 :=
      le_of_tendsto_of_tendsto hlim_w hlim_z (Eventually.of_forall hsq_le)
    have hne₀ := boxSimplexSet_truncated_nonempty hδ₀.1 hδ₀.2
    have hnorm_le : ‖WithLp.toLp 2 y - WithLp.toLp 2 u₀‖ ≤
        ‖boxSimplexProj (fun _ ↦ δ₀) (fun _ ↦ 1) 1 (WithLp.toLp 2 u₀) - WithLp.toLp 2 u₀‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      simpa [EuclideanSpace.real_norm_sq_eq, v₀, truncatedSimplexClip_apply] using hsq_lim
    have heq_lp := eq_boxSimplexProj_of_norm_sub_le hne₀
      ((mem_boxSimplexSet_toLp_iff hδ₀.1).mpr hy_mem) hnorm_le
    funext i
    exact congrArg (fun g : EuclideanSpace ℝ ι ↦ g i) heq_lp

/-- Joint sequential continuity of `(δ, u) ↦ truncatedSimplexClip δ u` on valid thresholds
`0 ≤ δ ≤ (Fintype.card ι : ℝ)⁻¹`. -/
theorem tendsto_truncatedSimplexClip [Nonempty ι] {δ : ℕ → ℝ} {δ₀ : ℝ}
    (hδ : ∀ n, 0 ≤ δ n ∧ δ n ≤ (Fintype.card ι : ℝ)⁻¹)
    (hδ₀ : 0 ≤ δ₀ ∧ δ₀ ≤ (Fintype.card ι : ℝ)⁻¹)
    (hδ_lim : Tendsto δ atTop (𝓝 δ₀))
    {u : ℕ → ι → ℝ} {u₀ : ι → ℝ} (hu_lim : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n ↦ truncatedSimplexClip (δ n) (u n)) atTop
      (𝓝 (truncatedSimplexClip δ₀ u₀)) := by
  have hfixed := tendsto_truncatedSimplexClip_fixed hδ hδ₀ hδ_lim u₀
  have hdiff : Tendsto (fun n ↦ truncatedSimplexClip (δ n) (u n) -
      truncatedSimplexClip (δ n) u₀) atTop (𝓝 (0 : ι → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro i
    have hsum_zero : Tendsto (fun n ↦ ∑ j : ι, (u n j - u₀ j) ^ 2) atTop (𝓝 (0 : ℝ)) := by
      have h := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ ↦
        (((continuous_apply j).continuousAt.tendsto.comp hu_lim).sub_const (u₀ j)).pow 2
      simpa using h
    have hsq_zero : Tendsto (fun n ↦ (truncatedSimplexClip (δ n) (u n) i -
        truncatedSimplexClip (δ n) u₀ i) ^ 2) atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hsum_zero
      let f : ι → ℝ := fun j ↦
        (truncatedSimplexClip (δ n) (u n) j - truncatedSimplexClip (δ n) u₀ j) ^ 2
      calc f i ≤ ∑ j : ι, f j :=
            Finset.single_le_sum (f := f) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        _ ≤ ∑ j : ι, (u n j - u₀ j) ^ 2 :=
            sum_sq_truncatedSimplexClip_sub_le (hδ n).1 (hδ n).2 (u n) u₀
    have habs_zero : Tendsto (fun n ↦ |truncatedSimplexClip (δ n) (u n) i -
        truncatedSimplexClip (δ n) u₀ i|) atTop (𝓝 (0 : ℝ)) := by
      have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero)
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun n ↦ Real.sqrt_sq_eq_abs _
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_zero)
  simpa using hdiff.add hfixed

end TruncatedSimplexClip

section UniformMix

variable {ι : Type*} [Fintype ι]

/-- Uniform mixing (`ε`-greedy convex combination with the uniform distribution) on `ι → ℝ`. -/
noncomputable def uniformMix (ε : ℝ) (u : ι → ℝ) : ι → ℝ :=
  fun i ↦ (1 - ε) * u i + ε / (Fintype.card ι : ℝ)

theorem uniformMix_def (ε : ℝ) (u : ι → ℝ) :
    uniformMix ε u = fun i ↦ (1 - ε) * u i + ε / (Fintype.card ι : ℝ) := rfl

@[simp, grind =]
theorem uniformMix_apply (ε : ℝ) (u : ι → ℝ) (i : ι) :
    uniformMix ε u i = (1 - ε) * u i + ε / (Fintype.card ι : ℝ) := rfl

@[simp]
theorem uniformMix_zero (u : ι → ℝ) : uniformMix 0 u = u := by
  funext i
  simp [uniformMix_apply]

@[simp]
theorem uniformMix_one (u : ι → ℝ) :
    uniformMix 1 u = fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹ := by
  funext i
  simp [uniformMix_apply, one_div]

/-- Uniform mixing preserves probability distributions for `0 ≤ ε ≤ 1`. -/
theorem isProbDist_uniformMix [Nonempty ι] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {u : ι → ℝ} (hu : ProbabilityTheory.IsProbDist u) :
    ProbabilityTheory.IsProbDist (uniformMix ε u) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [uniformMix_apply]
    have h1 : 0 ≤ (1 - ε) * u i := mul_nonneg (sub_nonneg.mpr hε1) (hu.nonneg i)
    have h2 : 0 ≤ ε / (Fintype.card ι : ℝ) := div_nonneg hε0 (Nat.cast_nonneg _)
    linarith
  · simp only [uniformMix_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hu.sum_eq_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    ring

/-- Coordinate lower bound `ε / |ι| ≤ uniformMix ε u i` for `ε ≤ 1` and a probability
distribution `u`. -/
theorem le_uniformMix {ε : ℝ} (hε1 : ε ≤ 1) {u : ι → ℝ}
    (hu : ProbabilityTheory.IsProbDist u) (i : ι) :
    ε / (Fintype.card ι : ℝ) ≤ uniformMix ε u i := by
  rw [uniformMix_apply]
  have h1 : 0 ≤ (1 - ε) * u i := mul_nonneg (sub_nonneg.mpr hε1) (hu.nonneg i)
  linarith

/-- Uniform mixing maps probability distributions into `truncatedSimplexSet ι (ε / |ι|)`. -/
theorem uniformMix_mem_truncatedSimplexSet [Nonempty ι] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {u : ι → ℝ} (hu : ProbabilityTheory.IsProbDist u) :
    uniformMix ε u ∈ truncatedSimplexSet ι (ε / (Fintype.card ι : ℝ)) :=
  ⟨le_uniformMix hε1 hu, (isProbDist_uniformMix hε0 hε1 hu).sum_eq_one⟩

/-- `ℓ¹`-perturbation bound for uniform mixing: `l1NormVec (uniformMix ε u - u) ≤ 2 * ε`. -/
theorem l1NormVec_uniformMix_sub_le [Nonempty ι] {ε : ℝ} (hε0 : 0 ≤ ε)
    {u : ι → ℝ} (hu : ProbabilityTheory.IsProbDist u) :
    GameTheory.l1NormVec (uniformMix ε u - u) ≤ 2 * ε := by
  let unif : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hdiff : uniformMix ε u - u = ε • (unif - u) := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, uniformMix_apply, unif, div_eq_mul_inv]
    ring
  rw [hdiff, GameTheory.l1NormVec_smul, abs_of_nonneg hε0, sub_eq_add_neg]
  have htri := GameTheory.l1NormVec_add_le unif (-u)
  rw [GameTheory.l1NormVec_neg, GameTheory.l1NormVec_of_isProbDist GameTheory.isProbDist_uniform,
    GameTheory.l1NormVec_of_isProbDist hu] at htri
  nlinarith

/-- Joint continuity of `(ε, u) ↦ uniformMix ε u` on `ℝ × (ι → ℝ)`. -/
theorem continuous_uniformMix :
    Continuous (fun p : ℝ × (ι → ℝ) ↦ uniformMix (ι := ι) p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun p : ℝ × (ι → ℝ) ↦ (1 - p.1) * p.2 i + p.1 / (Fintype.card ι : ℝ))
  fun_prop

end UniformMix

section Witnesses

/-- Non-degenerate `Fin 2` witness: clipping `(1, 0)` onto `Δ_{1/4}` yields `(3/4, 1/4)`. -/
theorem truncatedSimplexClip_fin2_witness :
    truncatedSimplexClip (1 / 4 : ℝ) ![1, 0] = ![3 / 4, 1 / 4] := by
  have hlu : ∀ _i : Fin 2, (1 / 4 : ℝ) ≤ 1 := fun _ ↦ by norm_num
  have hsum : waterFillSum (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) (fun _ ↦ 1)
      (WithLp.toLp 2 ![1, 0]) (1 / 4) = 1 := by
    simp only [waterFillSum_def, Fin.sum_univ_two, waterFillVec_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hproj := waterFillVec_eq_boxSimplexProj hlu hsum
  funext i
  rw [truncatedSimplexClip_apply, ← hproj]
  fin_cases i <;> simp; norm_num

/-- Non-degenerate `Fin 3` witness: clipping `(1, 0, 0)` onto `Δ_{1/6}` yields
`(2/3, 1/6, 1/6)`. -/
theorem truncatedSimplexClip_fin3_witness :
    truncatedSimplexClip (1 / 6 : ℝ) ![1, 0, 0] = ![2 / 3, 1 / 6, 1 / 6] := by
  have hlu : ∀ _i : Fin 3, (1 / 6 : ℝ) ≤ 1 := fun _ ↦ by norm_num
  have hsum : waterFillSum (fun _ : Fin 3 ↦ (1 / 6 : ℝ)) (fun _ ↦ 1)
      (WithLp.toLp 2 ![1, 0, 0]) (1 / 3) = 1 := by
    simp only [waterFillSum_def, Fin.sum_univ_three, waterFillVec_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hproj := waterFillVec_eq_boxSimplexProj hlu hsum
  funext i
  rw [truncatedSimplexClip_apply, ← hproj]
  fin_cases i <;> simp <;> norm_num

/-- Non-degenerate `Fin 2` witness for `uniformMix`: mixing `(1, 0)` with `ε = 1/2` yields
`(3/4, 1/4)`. -/
theorem uniformMix_fin2_witness :
    uniformMix (1 / 2 : ℝ) ![1, 0] = ![3 / 4, 1 / 4] := by
  funext i
  fin_cases i <;> simp [uniformMix_apply] <;> norm_num

/-- Sharpness witness: `truncatedSimplexSet (Fin 2) (2 / 3)` is empty since `2 / 3 > 1 / 2`. -/
theorem truncatedSimplexSet_fin2_empty : truncatedSimplexSet (Fin 2) (2 / 3) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro u hu
  have hne : (truncatedSimplexSet (Fin 2) (2 / 3)).Nonempty := ⟨u, hu⟩
  rw [truncatedSimplexSet_nonempty_iff] at hne
  norm_num at hne

end Witnesses

end BoxProjection

end
