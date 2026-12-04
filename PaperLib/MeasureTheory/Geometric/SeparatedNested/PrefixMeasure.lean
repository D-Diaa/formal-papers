module

public import PaperLib.MeasureTheory.Geometric.SeparatedNested.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat

/-!
# Coherent Prefix Measures and Incidence Bounds for Separated Nested Structures

Projective-limit construction of balanced probability measures on the limit set `snsLimitSet ℐ`
of a Separated Nested Structure, together with the small-diameter two-interval incidence bound and
ultrafilter cluster-weight extraction.

## Main declarations

- `MeasureTheory.card_sns_inter_le_two`: a subset $V \subseteq \mathbb{R}$ of extended diameter
  $< \delta$ intersects at most two intervals of $\mathcal{I}_m$ when every interval in
  $\mathcal{I}_m$ has length $\ge \delta$.
- `MeasureTheory.exists_sns_gap_bracket_pow`: dyadic/geometric level bracketing for positive
  diameters.
- `MeasureTheory.exists_sns_ultrafilter_weights`: coherent ultrafilter cluster weights
  $p(m, I) \le C' / \#\mathcal{I}_m$.
- `MeasureTheory.exists_sns_pushforward_measure`: pushforward measure $\mu$ supported on
  $E(\mathcal{I})$ via `TauCeti.Measure.exists_map_frestrictLe_eq`.
-/

public section

namespace MeasureTheory

open Filter Set
open scoped ENNReal NNReal Topology

@[ext]
private structure SNSNode (ℐ : ℕ → Set (Set ℝ)) (n : ℕ) where
  val : Set ℝ
  mem : val ∈ ℐ (n + 1)

private instance instMeasurableSpaceSNSNode (ℐ : ℕ → Set (Set ℝ)) (n : ℕ) :
    MeasurableSpace (SNSNode ℐ n) := ⊤

private lemma finite_snsNode {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (m : ℕ) : Finite (SNSNode ℐ m) :=
  have _ : Finite {I : Set ℝ // I ∈ ℐ (m + 1)} := (hℐ.finite (m + 1)).to_subtype
  Finite.of_equiv {I : Set ℝ // I ∈ ℐ (m + 1)}
    { toFun := fun I ↦ ⟨I.1, I.2⟩
      invFun := fun I ↦ ⟨I.val, I.mem⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def castNode {ℐ : ℕ → Set (Set ℝ)} {m n : ℕ} (h : m = n) (I : SNSNode ℐ m) :
    SNSNode ℐ n :=
  ⟨I.val, h ▸ I.mem⟩

private lemma exists_mem_subset_of_le {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) :
    ∀ k m : ℕ, ∀ J ∈ ℐ (m + k), ∃ I ∈ ℐ m, J ⊆ I
  | 0, m, J, hJ => ⟨J, hJ, Subset.rfl⟩
  | k + 1, m, J, hJ => by
    rw [← Nat.add_assoc] at hJ
    obtain ⟨K, ⟨hK, hJK⟩, -⟩ := hℐ.existsUnique_parent (m + k) hJ
    obtain ⟨I, hI, hKI⟩ := exists_mem_subset_of_le hℐ k m K hK
    exact ⟨I, hI, hJK.trans hKI⟩

private lemma eq_of_subset_of_interior_nonempty {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) {m : ℕ} {I I' K : Set ℝ}
    (hI : I ∈ ℐ m) (hI' : I' ∈ ℐ m) (hKI : K ⊆ I) (hKI' : K ⊆ I')
    (hne : (interior K).Nonempty) : I = I' := by
  by_contra hne_eq
  obtain ⟨x, hx⟩ := hne
  have hx_inter : x ∈ interior I ∩ interior I' :=
    ⟨interior_mono hKI hx, interior_mono hKI' hx⟩
  rw [hℐ.disjoint_interior m hI hI' hne_eq] at hx_inter
  exact hx_inter

private lemma interior_nonempty_of_volume_pos {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) {n : ℕ} {I : Set ℝ}
    (hI : I ∈ ℐ n) (hpos : 0 < (volume I).toReal) : (interior I).Nonempty := by
  obtain ⟨a, b, hab, rfl⟩ := hℐ.exists_Icc n hI
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), sub_pos] at hpos
  rw [interior_Icc]
  exact nonempty_Ioo.mpr hpos

private lemma sum_ncard_powerset_eq {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ)
    (hvol : ∀ n : ℕ, 1 ≤ n → ∀ J ∈ ℐ n, 0 < (volume J).toReal)
    {m k : ℕ} (hmk : m ≤ k + 1) :
    ∑' I : ↥(ℐ m), (ℐ (k + 1) ∩ Set.powerset I.1).ncard = (ℐ (k + 1)).ncard := by
  classical
  have _ : Finite ↥(ℐ m) := (hℐ.finite m).to_subtype
  have _ : Fintype ↥(ℐ m) := Fintype.ofFinite _
  let F : Set ℝ → Finset (Set ℝ) := fun I ↦ (hℐ.finite (k + 1)).toFinset.filter (· ⊆ I)
  have hcard_eq : ∀ I : Set ℝ, (ℐ (k + 1) ∩ Set.powerset I).ncard = (F I).card := fun I ↦ by
    rw [← Set.ncard_coe_finset (F I)]
    congr 1; ext J
    dsimp only [F]
    simp only [Set.mem_inter_iff, Set.mem_powerset_iff, Finset.mem_coe, Finset.mem_filter,
      Set.Finite.mem_toFinset]
  simp_rw [hcard_eq, tsum_fintype]
  have hdisj : ((Finset.univ : Finset ↥(ℐ m)) : Set ↥(ℐ m)).PairwiseDisjoint (fun I ↦ F I.1) := by
    intro I _ I' _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro J hJI hJI'
    simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset] at hJI hJI'
    have hne_int := interior_nonempty_of_volume_pos hℐ hJI.1 (hvol (k + 1) (Nat.succ_pos k) J hJI.1)
    exact hne (Subtype.ext (eq_of_subset_of_interior_nonempty hℐ I.2 I'.2 hJI.2 hJI'.2 hne_int))
  rw [← Finset.card_biUnion hdisj]
  have hunion : (Finset.univ : Finset ↥(ℐ m)).biUnion (fun I ↦ F I.1) =
      (hℐ.finite (k + 1)).toFinset := by
    ext J
    simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      Set.Finite.mem_toFinset]
    refine ⟨fun ⟨_, hJ, _⟩ ↦ hJ, fun hJ ↦ ?_⟩
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hmk
    obtain ⟨I, hI, hJI⟩ := exists_mem_subset_of_le hℐ k' m J (hk' ▸ hJ)
    exact ⟨⟨I, hI⟩, hJ, hJI⟩
  rw [hunion, ← Set.ncard_coe_finset ((hℐ.finite (k + 1)).toFinset)]
  congr 1; ext J; simp

private lemma sum_ncard_powerset_child_eq {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ)
    (hvol : ∀ n : ℕ, 1 ≤ n → ∀ J ∈ ℐ n, 0 < (volume J).toReal)
    {m k : ℕ} (hmk : m + 1 ≤ k + 1) {I : Set ℝ} (hI : I ∈ ℐ m) :
    ∑' L : ↥(ℐ (m + 1) ∩ Set.powerset I), (ℐ (k + 1) ∩ Set.powerset L.1).ncard =
      (ℐ (k + 1) ∩ Set.powerset I).ncard := by
  classical
  have _ : Finite ↥(ℐ (m + 1) ∩ Set.powerset I) :=
    ((hℐ.finite (m + 1)).inter_of_left _).to_subtype
  have _ : Fintype ↥(ℐ (m + 1) ∩ Set.powerset I) := Fintype.ofFinite _
  let F : Set ℝ → Finset (Set ℝ) := fun L ↦ (hℐ.finite (k + 1)).toFinset.filter (· ⊆ L)
  have hcard_eq : ∀ L : Set ℝ, (ℐ (k + 1) ∩ Set.powerset L).ncard = (F L).card := fun L ↦ by
    rw [← Set.ncard_coe_finset (F L)]
    congr 1; ext J
    dsimp only [F]
    simp only [Set.mem_inter_iff, Set.mem_powerset_iff, Finset.mem_coe, Finset.mem_filter,
      Set.Finite.mem_toFinset]
  simp_rw [hcard_eq, tsum_fintype]
  have hdisj :
      ((Finset.univ : Finset ↥(ℐ (m + 1) ∩ Set.powerset I)) :
        Set ↥(ℐ (m + 1) ∩ Set.powerset I)).PairwiseDisjoint (fun L ↦ F L.1) := by
    intro L _ L' _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro J hJL hJL'
    simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset] at hJL hJL'
    have hne_int := interior_nonempty_of_volume_pos hℐ hJL.1 (hvol (k + 1) (Nat.succ_pos k) J hJL.1)
    exact hne (Subtype.ext
      (eq_of_subset_of_interior_nonempty hℐ L.2.1 L'.2.1 hJL.2 hJL'.2 hne_int))
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext J
  simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
    Set.Finite.mem_toFinset]
  refine ⟨fun ⟨L, hJL, hJsub⟩ ↦ ⟨hJL, hJsub.trans L.2.2⟩, fun ⟨hJ, hJI⟩ ↦ ?_⟩
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hmk
  obtain ⟨L, hL, hJL⟩ := exists_mem_subset_of_le hℐ k' (m + 1) J (hk' ▸ hJ)
  obtain ⟨I', ⟨hI', hLI'⟩, -⟩ := hℐ.existsUnique_parent m hL
  have hne_int := interior_nonempty_of_volume_pos hℐ hJ (hvol (k + 1) (Nat.succ_pos k) J hJ)
  have hII' : I' = I :=
    eq_of_subset_of_interior_nonempty hℐ hI' hI (hJL.trans hLI') hJI hne_int
  exact ⟨⟨L, hL, hII' ▸ hLI'⟩, hJ, hJL⟩

private lemma Icc_disjoint_endpoints_of_interior_disjoint {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hdisj : interior (Set.Icc a₁ b₁) ∩ interior (Set.Icc a₂ b₂) = ∅) :
    b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
  by_contra hnot
  push Not at hnot
  have hlt : max a₁ a₂ < min b₁ b₂ := lt_min (max_lt h₁ hnot.1) (max_lt hnot.2 h₂)
  have hx1 : (max a₁ a₂ + min b₁ b₂) / 2 ∈ interior (Set.Icc a₁ b₁) := by
    rw [interior_Icc]
    exact ⟨lt_of_le_of_lt (le_max_left a₁ a₂) (by linarith),
      lt_of_lt_of_le (by linarith) (min_le_left b₁ b₂)⟩
  have hx2 : (max a₁ a₂ + min b₁ b₂) / 2 ∈ interior (Set.Icc a₂ b₂) := by
    rw [interior_Icc]
    exact ⟨lt_of_le_of_lt (le_max_right a₁ a₂) (by linarith),
      lt_of_lt_of_le (by linarith) (min_le_right b₁ b₂)⟩
  have hmem : (max a₁ a₂ + min b₁ b₂) / 2 ∈
      interior (Set.Icc a₁ b₁) ∩ interior (Set.Icc a₂ b₂) := ⟨hx1, hx2⟩
  rw [hdisj] at hmem
  exact hmem

private lemma three_intervals_gap {a₁ b₁ a₂ b₂ a₃ b₃ δ x₁ x₂ x₃ : ℝ} (hδ : 0 < δ)
    (h₁ : δ ≤ b₁ - a₁) (h₂ : δ ≤ b₂ - a₂) (h₃ : δ ≤ b₃ - a₃)
    (h12 : b₁ ≤ a₂ ∨ b₂ ≤ a₁) (h13 : b₁ ≤ a₃ ∨ b₃ ≤ a₁) (h23 : b₂ ≤ a₃ ∨ b₃ ≤ a₂)
    (hx₁ : x₁ ∈ Set.Icc a₁ b₁) (hx₂ : x₂ ∈ Set.Icc a₂ b₂) (hx₃ : x₃ ∈ Set.Icc a₃ b₃) :
    δ ≤ max (|x₁ - x₂|) (max (|x₁ - x₃|) (|x₂ - x₃|)) := by
  have habs_sub : ∀ u v : ℝ, v - u ≤ |u - v| := fun u v ↦ by
    rw [abs_sub_comm]; exact le_abs_self _
  rcases h12 with h12 | h21 <;> rcases h13 with h13 | h31 <;> rcases h23 with h23 | h32
  · exact le_max_of_le_right (le_max_of_le_left
      ((by linarith [hx₁.2, hx₃.1] : δ ≤ x₃ - x₁).trans (habs_sub x₁ x₃)))
  · exact le_max_of_le_left
      ((by linarith [hx₁.2, hx₂.1] : δ ≤ x₂ - x₁).trans (habs_sub x₁ x₂))
  · linarith
  · exact le_max_of_le_right (le_max_of_le_right
      ((by linarith [hx₃.2, hx₂.1] : δ ≤ x₂ - x₃).trans (le_abs_self _)))
  · exact le_max_of_le_right (le_max_of_le_right
      ((by linarith [hx₂.2, hx₃.1] : δ ≤ x₃ - x₂).trans (habs_sub x₂ x₃)))
  · linarith
  · exact le_max_of_le_left
      ((by linarith [hx₂.2, hx₁.1] : δ ≤ x₁ - x₂).trans (le_abs_self _))
  · exact le_max_of_le_right (le_max_of_le_left
      ((by linarith [hx₃.2, hx₁.1] : δ ≤ x₁ - x₃).trans (le_abs_self _)))

/-- **Small-diameter incidence bound**: when every level-$m$ interval of a separated nested
structure has length at least $\delta > 0$, any set $V \subseteq \mathbb{R}$ with
$\mathrm{ediam}(V) < \delta$ intersects at most two intervals of $\mathcal{I}_m$. -/
theorem card_sns_inter_le_two {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hlen : ∀ I ∈ ℐ m, δ ≤ (volume I).toReal)
    {V : Set ℝ} (hdiam : Metric.ediam V < ENNReal.ofReal δ) :
    {I ∈ ℐ m | (V ∩ I).Nonempty}.ncard ≤ 2 := by
  classical
  let H := (hℐ.finite m).toFinset.filter fun I ↦ (V ∩ I).Nonempty
  have hcard_eq : {I ∈ ℐ m | (V ∩ I).Nonempty}.ncard = H.card := by
    rw [← Set.ncard_coe_finset H]
    congr 1; ext I; simp [H]
  rw [hcard_eq]
  by_contra hgt
  have h3 : 2 < H.card := not_le.mp hgt
  obtain ⟨I₁, hI₁⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  let H₁ := H.erase I₁
  have hH₁_card : 1 < H₁.card := by rw [Finset.card_erase_of_mem hI₁]; omega
  obtain ⟨I₂, hI₂⟩ := Finset.card_pos.mp (by omega : 0 < H₁.card)
  have h12 : I₁ ≠ I₂ := (Finset.ne_of_mem_erase hI₂).symm
  have hI₂' : I₂ ∈ H := Finset.mem_of_mem_erase hI₂
  let H₂ := H₁.erase I₂
  have hH₂_card : 0 < H₂.card := by rw [Finset.card_erase_of_mem hI₂]; omega
  obtain ⟨I₃, hI₃⟩ := Finset.card_pos.mp hH₂_card
  have h23 : I₂ ≠ I₃ := (Finset.ne_of_mem_erase hI₃).symm
  have hI₃_H₁ : I₃ ∈ H₁ := Finset.mem_of_mem_erase hI₃
  have h13 : I₁ ≠ I₃ := (Finset.ne_of_mem_erase hI₃_H₁).symm
  have hI₃' : I₃ ∈ H := Finset.mem_of_mem_erase hI₃_H₁
  simp only [H, Finset.mem_filter, Set.Finite.mem_toFinset] at hI₁ hI₂' hI₃'
  obtain ⟨a₁, b₁, hab₁, hI₁_eq⟩ := hℐ.exists_Icc m hI₁.1
  obtain ⟨a₂, b₂, hab₂, hI₂_eq⟩ := hℐ.exists_Icc m hI₂'.1
  obtain ⟨a₃, b₃, hab₃, hI₃_eq⟩ := hℐ.exists_Icc m hI₃'.1
  have hl₁ : δ ≤ b₁ - a₁ := by
    have h := hlen _ hI₁.1
    rwa [hI₁_eq, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab₁)] at h
  have hl₂ : δ ≤ b₂ - a₂ := by
    have h := hlen _ hI₂'.1
    rwa [hI₂_eq, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab₂)] at h
  have hl₃ : δ ≤ b₃ - a₃ := by
    have h := hlen _ hI₃'.1
    rwa [hI₃_eq, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab₃)] at h
  have hdisj12 : interior (Set.Icc a₁ b₁) ∩ interior (Set.Icc a₂ b₂) = ∅ := by
    rw [← hI₁_eq, ← hI₂_eq]; exact hℐ.disjoint_interior m hI₁.1 hI₂'.1 h12
  have hdisj13 : interior (Set.Icc a₁ b₁) ∩ interior (Set.Icc a₃ b₃) = ∅ := by
    rw [← hI₁_eq, ← hI₃_eq]; exact hℐ.disjoint_interior m hI₁.1 hI₃'.1 h13
  have hdisj23 : interior (Set.Icc a₂ b₂) ∩ interior (Set.Icc a₃ b₃) = ∅ := by
    rw [← hI₂_eq, ← hI₃_eq]; exact hℐ.disjoint_interior m hI₂'.1 hI₃'.1 h23
  have hsep₁₂ := Icc_disjoint_endpoints_of_interior_disjoint
    (by linarith [hδ, hl₁]) (by linarith [hδ, hl₂]) hdisj12
  have hsep₁₃ := Icc_disjoint_endpoints_of_interior_disjoint
    (by linarith [hδ, hl₁]) (by linarith [hδ, hl₃]) hdisj13
  have hsep₂₃ := Icc_disjoint_endpoints_of_interior_disjoint
    (by linarith [hδ, hl₂]) (by linarith [hδ, hl₃]) hdisj23
  obtain ⟨x₁, hx₁V, hx₁I⟩ := hI₁.2
  obtain ⟨x₂, hx₂V, hx₂I⟩ := hI₂'.2
  obtain ⟨x₃, hx₃V, hx₃I⟩ := hI₃'.2
  rw [hI₁_eq] at hx₁I; rw [hI₂_eq] at hx₂I; rw [hI₃_eq] at hx₃I
  have hgap := three_intervals_gap hδ hl₁ hl₂ hl₃ hsep₁₂ hsep₁₃ hsep₂₃ hx₁I hx₂I hx₃I
  have hlt_abs : ∀ {x y : ℝ}, x ∈ V → y ∈ V → |x - y| < δ := fun {x y} hx hy ↦ by
    have hed : edist x y < ENNReal.ofReal δ :=
      (Metric.edist_le_ediam_of_mem hx hy).trans_lt hdiam
    rw [edist_dist, Real.dist_eq] at hed
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hed
  have hlt12 := hlt_abs hx₁V hx₂V
  have hlt13 := hlt_abs hx₁V hx₃V
  have hlt23 := hlt_abs hx₂V hx₃V
  rcases le_max_iff.mp hgap with h12' | hrest
  · linarith
  · rcases le_max_iff.mp hrest with h13' | h23' <;> linarith

/-- Geometric-progression bracket: for $w \in (0, 1)$ and $0 < d < C w^{N_0}$, there exists
$m \ge N_0$ with $C w^{m+1} \le d < C w^m$. -/
lemma exists_sns_gap_bracket_pow {C w d : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) {N₀ : ℕ} (hd_pos : 0 < d) (hd_lt : d < C * w ^ N₀) :
    ∃ m ≥ N₀, C * w ^ (m + 1) ≤ d ∧ d < C * w ^ m := by
  classical
  have htend : Tendsto (fun m : ℕ ↦ C * w ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hw.1.le hw.2).const_mul C
  have hex : ∃ n : ℕ, N₀ ≤ n ∧ C * w ^ n ≤ d := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hd_pos))
    exact ⟨max N₀ M, le_max_left _ _, (hM _ (le_max_right _ _)).le⟩
  have hn_spec := Nat.find_spec hex
  have hn_gt : N₀ < Nat.find hex := by
    by_contra hle
    have hEq : Nat.find hex = N₀ := le_antisymm (not_lt.mp hle) hn_spec.1
    rw [hEq] at hn_spec
    linarith
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find hex ≠ 0)
  have hm_ge : N₀ ≤ m := by omega
  have hnot := Nat.find_min hex (m := m) (by omega)
  exact ⟨m, hm_ge, by simpa [hm_eq] using hn_spec.2, not_le.mp fun h ↦ hnot ⟨hm_ge, h⟩⟩

private noncomputable def parentNode {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (n : ℕ) (J : SNSNode ℐ (n + 1)) : SNSNode ℐ n :=
  ⟨Classical.choose (hℐ.existsUnique_parent (n + 1) J.mem),
    (Classical.choose_spec (hℐ.existsUnique_parent (n + 1) J.mem)).1.1⟩

private lemma parentNode_subset {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (n : ℕ) (J : SNSNode ℐ (n + 1)) :
    J.val ⊆ (parentNode hℐ n J).val :=
  (Classical.choose_spec (hℐ.existsUnique_parent (n + 1) J.mem)).1.2

private lemma eq_parentNode_of_subset {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (n : ℕ) {J : SNSNode ℐ (n + 1)} {I : SNSNode ℐ n}
    (hsub : J.val ⊆ I.val) : I = parentNode hℐ n J := by
  ext1
  exact (Classical.choose_spec (hℐ.existsUnique_parent (n + 1) J.mem)).2 I.val ⟨I.mem, hsub⟩

private def IsNestedPrefix {ℐ : ℕ → Set (Set ℝ)} (n : ℕ)
    (x : ∀ i : Finset.Iic n, SNSNode ℐ i.1) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 ≤ n),
    (x ⟨i + 1, Finset.mem_Iic.mpr hi⟩).val ⊆
      (x ⟨i, Finset.mem_Iic.mpr (Nat.le_of_succ_le hi)⟩).val

private noncomputable def liftPrefix {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) :
    (n : ℕ) → SNSNode ℐ n → ∀ i : Finset.Iic n, SNSNode ℐ i.1
  | 0, I => fun i ↦ castNode (Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.2)).symm I
  | n + 1, I => fun i ↦
    if hi : i.1 = n + 1 then castNode hi.symm I
    else liftPrefix hℐ n (parentNode hℐ n I)
      ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp
        (lt_of_le_of_ne (Finset.mem_Iic.mp i.2) hi))⟩

private lemma liftPrefix_last {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (n : ℕ) (I : SNSNode ℐ n) :
    liftPrefix hℐ n I ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = I := by
  cases n
  · exact SNSNode.ext rfl
  · simp [liftPrefix, castNode]

private lemma liftPrefix_cast {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (n : ℕ) (I : SNSNode ℐ (n + 1))
    (i : Finset.Iic n) :
    liftPrefix hℐ (n + 1) I ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans n.le_succ)⟩ =
      liftPrefix hℐ n (parentNode hℐ n I) i := by
  have hi_ne : i.1 ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2))
  simp [liftPrefix, hi_ne]

private lemma isNestedPrefix_liftPrefix {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) :
    ∀ (n : ℕ) (I : SNSNode ℐ n), IsNestedPrefix n (liftPrefix hℐ n I)
  | 0, _, _, hi => by omega
  | n + 1, I, i, hi => by
    rcases eq_or_lt_of_le hi with h_eq | h_lt
    · have hsub1 : (⟨i + 1, Finset.mem_Iic.mpr hi⟩ : Finset.Iic (n + 1)) =
          ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ := Subtype.ext (show i + 1 = n + 1 by omega)
      have hsub2 : (⟨i, Finset.mem_Iic.mpr (Nat.le_of_succ_le hi)⟩ : Finset.Iic (n + 1)) =
          ⟨n, Finset.mem_Iic.mpr n.le_succ⟩ := Subtype.ext (show i = n by omega)
      rw [hsub1, hsub2, liftPrefix_last, liftPrefix_cast hℐ n I ⟨n, Finset.mem_Iic.mpr le_rfl⟩,
        liftPrefix_last]
      exact parentNode_subset hℐ n I
    · have hle : i + 1 ≤ n := Nat.lt_succ_iff.mp h_lt
      rw [liftPrefix_cast hℐ n I ⟨i + 1, Finset.mem_Iic.mpr hle⟩,
        liftPrefix_cast hℐ n I ⟨i, Finset.mem_Iic.mpr (Nat.le_of_succ_le hle)⟩]
      exact isNestedPrefix_liftPrefix hℐ n (parentNode hℐ n I) i hle

private lemma eq_liftPrefix_of_isNestedPrefix {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) :
    ∀ (n : ℕ) (x : ∀ i : Finset.Iic n, SNSNode ℐ i.1),
      IsNestedPrefix n x →
        x = liftPrefix hℐ n (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
  | 0, x, _ => by
    funext i
    have hi0 : i.1 = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.2)
    apply SNSNode.ext
    cases i with | mk iv hiv =>
      subst hi0
      rfl
  | n + 1, x, hx => by
    let x' : ∀ i : Finset.Iic n, SNSNode ℐ i.1 :=
      fun i ↦ x ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans n.le_succ)⟩
    have hx' : IsNestedPrefix n x' := fun i hi ↦ hx i (hi.trans n.le_succ)
    have hpar : x' ⟨n, Finset.mem_Iic.mpr le_rfl⟩ =
        parentNode hℐ n (x ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩) :=
      eq_parentNode_of_subset hℐ n (hx n le_rfl)
    have ih := eq_liftPrefix_of_isNestedPrefix hℐ n x' hx'
    rw [hpar] at ih
    funext i
    rcases eq_or_lt_of_le (Finset.mem_Iic.mp i.2) with hi_eq | hi_lt
    · apply SNSNode.ext
      cases i with | mk iv hiv =>
        subst hi_eq
        simp [liftPrefix, castNode]
    · have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp hi_lt
      have heq_x := congr_fun ih ⟨i.1, Finset.mem_Iic.mpr hi_le⟩
      dsimp only [x'] at heq_x
      have hcast := liftPrefix_cast hℐ n (x ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
        ⟨i.1, Finset.mem_Iic.mpr hi_le⟩
      exact heq_x.trans hcast.symm

private lemma measure_coe_finset_eq_sum_singleton {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) (S : Finset α) :
    μ (S : Set α) = ∑ x ∈ S, μ {x} := by
  classical
  have hS : (S : Set α) = ⋃ x ∈ S, ({x} : Set α) := by ext x; simp
  rw [hS, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ MeasurableSet.singleton x)]

private noncomputable def snsPrefixMeasure {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (p : ℕ → Set ℝ → ℝ)
    (hp_nonneg : ∀ m I, 0 ≤ p m I)
    (hp_sum : ∀ m, 1 ≤ m → ∑' I : ↥(ℐ m), p m I.1 = 1) (n : ℕ) :
    Measure (∀ i : Finset.Iic n, SNSNode ℐ i.1) := by
  classical
  have _ : ∀ m, Finite (SNSNode ℐ m) := finite_snsNode hℐ
  have _ : Fintype (∀ i : Finset.Iic n, SNSNode ℐ i.1) := Fintype.ofFinite _
  have _ : Fintype (SNSNode ℐ n) := Fintype.ofFinite _
  have _ : Finite ↥(ℐ (n + 1)) := (hℐ.finite (n + 1)).to_subtype
  have _ : Fintype ↥(ℐ (n + 1)) := Fintype.ofFinite _
  let w : (∀ i : Finset.Iic n, SNSNode ℐ i.1) → ℝ≥0∞ := fun x ↦
    if IsNestedPrefix n x then ENNReal.ofReal (p (n + 1) (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩).val)
    else 0
  have hw_sum : ∑ x : (∀ i : Finset.Iic n, SNSNode ℐ i.1), w x = 1 := by
    let S : Finset (∀ i : Finset.Iic n, SNSNode ℐ i.1) :=
      Finset.univ.image (liftPrefix hℐ n)
    have hsub : ∑ x : (∀ i : Finset.Iic n, SNSNode ℐ i.1), w x = ∑ x ∈ S, w x := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hxS ↦ ?_).symm
      by_cases hxnest : IsNestedPrefix n x
      · exfalso
        exact hxS (Finset.mem_image.mpr ⟨x ⟨n, Finset.mem_Iic.mpr le_rfl⟩, Finset.mem_univ _,
          (eq_liftPrefix_of_isNestedPrefix hℐ n x hxnest).symm⟩)
      · simp [w, hxnest]
    have hinj : Function.Injective (liftPrefix hℐ n) := fun I₁ I₂ h ↦ by
      have h' := congr_fun h ⟨n, Finset.mem_Iic.mpr le_rfl⟩
      rwa [liftPrefix_last, liftPrefix_last] at h'
    rw [hsub, Finset.sum_image (fun I₁ _ I₂ _ h ↦ hinj h)]
    have hw_eval : ∀ I : SNSNode ℐ n,
        w (liftPrefix hℐ n I) = ENNReal.ofReal (p (n + 1) I.val) := fun I ↦ by
      simp [w, isNestedPrefix_liftPrefix hℐ n I, liftPrefix_last]
    simp_rw [hw_eval]
    let e : SNSNode ℐ n ≃ ↥(ℐ (n + 1)) :=
      { toFun := fun I ↦ ⟨I.val, I.mem⟩
        invFun := fun I ↦ ⟨I.1, I.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e (fun I ↦ ENNReal.ofReal (p (n + 1) I.val))
      (fun I ↦ ENNReal.ofReal (p (n + 1) I.1)) (fun _ ↦ rfl)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun I _ ↦ hp_nonneg (n + 1) I.1)]
    have hsum_tsum := hp_sum (n + 1) (Nat.succ_pos n)
    rw [tsum_fintype] at hsum_tsum
    rw [hsum_tsum, ENNReal.ofReal_one]
  exact (PMF.ofFintype w hw_sum).toMeasure

private lemma snsPrefixMeasure_isProbabilityMeasure {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (p : ℕ → Set ℝ → ℝ)
    (hp_nonneg : ∀ m I, 0 ≤ p m I)
    (hp_sum : ∀ m, 1 ≤ m → ∑' I : ↥(ℐ m), p m I.1 = 1) (n : ℕ) :
    IsProbabilityMeasure (snsPrefixMeasure hℐ p hp_nonneg hp_sum n) := by
  dsimp only [snsPrefixMeasure]
  infer_instance

private lemma snsPrefixMeasure_apply_singleton_of_isNestedPrefix {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (p : ℕ → Set ℝ → ℝ)
    (hp_nonneg : ∀ m I, 0 ≤ p m I)
    (hp_sum : ∀ m, 1 ≤ m → ∑' I : ↥(ℐ m), p m I.1 = 1)
    {n : ℕ} {x : ∀ i : Finset.Iic n, SNSNode ℐ i.1} (hx : IsNestedPrefix n x) :
    snsPrefixMeasure hℐ p hp_nonneg hp_sum n {x} =
      ENNReal.ofReal (p (n + 1) (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩).val) := by
  classical
  have _ : ∀ m, Finite (SNSNode ℐ m) := finite_snsNode hℐ
  have _ : Fintype (∀ i : Finset.Iic n, SNSNode ℐ i.1) := Fintype.ofFinite _
  dsimp only [snsPrefixMeasure]
  rw [PMF.toMeasure_apply_singleton _ x (MeasurableSet.singleton x)]
  change (if IsNestedPrefix n x then
      ENNReal.ofReal (p (n + 1) (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩).val) else 0) = _
  simp [hx]

private lemma snsPrefixMeasure_apply_singleton_of_not_isNestedPrefix {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (p : ℕ → Set ℝ → ℝ)
    (hp_nonneg : ∀ m I, 0 ≤ p m I)
    (hp_sum : ∀ m, 1 ≤ m → ∑' I : ↥(ℐ m), p m I.1 = 1)
    {n : ℕ} {x : ∀ i : Finset.Iic n, SNSNode ℐ i.1} (hx : ¬ IsNestedPrefix n x) :
    snsPrefixMeasure hℐ p hp_nonneg hp_sum n {x} = 0 := by
  classical
  have _ : ∀ m, Finite (SNSNode ℐ m) := finite_snsNode hℐ
  have _ : Fintype (∀ i : Finset.Iic n, SNSNode ℐ i.1) := Fintype.ofFinite _
  dsimp only [snsPrefixMeasure]
  rw [PMF.toMeasure_apply_singleton _ x (MeasurableSet.singleton x)]
  change (if IsNestedPrefix n x then
      ENNReal.ofReal (p (n + 1) (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩).val) else 0) = 0
  simp [hx]

private lemma snsPrefixMeasure_coherent {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (p : ℕ → Set ℝ → ℝ)
    (hp_nonneg : ∀ m I, 0 ≤ p m I)
    (hp_sum : ∀ m, 1 ≤ m → ∑' I : ↥(ℐ m), p m I.1 = 1)
    (hp_child : ∀ m, 1 ≤ m → ∀ I ∈ ℐ m,
      p m I = ∑' J : ↥(ℐ (m + 1) ∩ Set.powerset I), p (m + 1) J.1)
    (n : ℕ) :
    (snsPrefixMeasure hℐ p hp_nonneg hp_sum (n + 1)).map
        (Preorder.frestrictLe₂ (π := fun i : ℕ ↦ SNSNode ℐ i) n.le_succ) =
      snsPrefixMeasure hℐ p hp_nonneg hp_sum n := by
  classical
  have _ : ∀ m, Finite (SNSNode ℐ m) := finite_snsNode hℐ
  have _ : Fintype (∀ i : Finset.Iic (n + 1), SNSNode ℐ i.1) := Fintype.ofFinite _
  have _ : Fintype (∀ i : Finset.Iic n, SNSNode ℐ i.1) := Fintype.ofFinite _
  have _ : Fintype (SNSNode ℐ (n + 1)) := Fintype.ofFinite _
  have _ : Countable (∀ i : Finset.Iic n, SNSNode ℐ i.1) := Finite.to_countable
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply (Preorder.measurable_frestrictLe₂ n.le_succ) (MeasurableSet.singleton y)]
  rw [show (Preorder.frestrictLe₂ (π := fun i : ℕ ↦ SNSNode ℐ i) n.le_succ) ⁻¹' {y} =
      ↑(Finset.univ.filter fun x ↦
        Preorder.frestrictLe₂ (π := fun i : ℕ ↦ SNSNode ℐ i) n.le_succ x = y) by
    ext x; simp, measure_coe_finset_eq_sum_singleton]
  by_cases hynest : IsNestedPrefix n y
  · let extY : SNSNode ℐ (n + 1) → ∀ i : Finset.Iic (n + 1), SNSNode ℐ i.1 :=
      fun J i ↦ if hi : i.1 = n + 1 then castNode hi.symm J
        else y ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp
          (lt_of_le_of_ne (Finset.mem_Iic.mp i.2) hi))⟩
    have hext_inj : Function.Injective extY := fun J₁ J₂ h ↦ by
      have h' := congr_fun h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
      exact SNSNode.ext (by simpa [extY, castNode] using congrArg SNSNode.val h')
    have hfilter_eq : (Finset.univ.filter fun x ↦
        Preorder.frestrictLe₂ (π := fun i : ℕ ↦ SNSNode ℐ i) n.le_succ x = y) =
        Finset.univ.image extY := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hxy ↦ ⟨x ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩, ?_⟩, fun ⟨J, hJ⟩ ↦ ?_⟩
      · funext i
        rcases eq_or_lt_of_le (Finset.mem_Iic.mp i.2) with hi_eq | hi_lt
        · apply SNSNode.ext
          cases i with | mk iv hiv => subst hi_eq; simp [extY, castNode]
        · have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp hi_lt
          have hi_ne : i.1 ≠ n + 1 := Nat.ne_of_lt hi_lt
          have hxy_i := congr_fun hxy ⟨i.1, Finset.mem_Iic.mpr hi_le⟩
          simpa [Preorder.frestrictLe₂_apply, extY, hi_ne] using hxy_i.symm
      · subst hJ
        ext i
        have hi_ne : i.1 ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2))
        simp [Preorder.frestrictLe₂_apply, extY, hi_ne]
    rw [hfilter_eq, Finset.sum_image (fun J₁ _ J₂ _ h ↦ hext_inj h)]
    have hnest_iff : ∀ J : SNSNode ℐ (n + 1),
        IsNestedPrefix (n + 1) (extY J) ↔ J.val ⊆ (y ⟨n, Finset.mem_Iic.mpr le_rfl⟩).val :=
      fun J ↦ by
        refine ⟨fun hnest ↦ ?_, fun hsub i hi ↦ ?_⟩
        · simpa [extY, castNode] using hnest n le_rfl
        · rcases eq_or_lt_of_le hi with h_eq | h_lt
          · have hi_eq : i = n := by omega
            subst hi_eq
            simpa [extY, castNode] using hsub
          · have hi_le : i + 1 ≤ n := Nat.lt_succ_iff.mp h_lt
            have hne1 : i ≠ n := by omega
            have hne0 : i ≠ n + 1 := by omega
            simpa [extY, hne1, hne0] using hynest i hi_le
    have hterm : ∀ J : SNSNode ℐ (n + 1),
        snsPrefixMeasure hℐ p hp_nonneg hp_sum (n + 1) {extY J} =
          if J.val ⊆ (y ⟨n, Finset.mem_Iic.mpr le_rfl⟩).val then
            ENNReal.ofReal (p (n + 2) J.val)
          else 0 := fun J ↦ by
      by_cases hJ : J.val ⊆ (y ⟨n, Finset.mem_Iic.mpr le_rfl⟩).val
      · simp only [hJ, ↓reduceIte]
        rw [snsPrefixMeasure_apply_singleton_of_isNestedPrefix hℐ p hp_nonneg hp_sum
          ((hnest_iff J).mpr hJ)]
        simp [extY, castNode]
      · simp only [hJ, ↓reduceIte]
        exact snsPrefixMeasure_apply_singleton_of_not_isNestedPrefix hℐ p hp_nonneg hp_sum
          (mt (hnest_iff J).mp hJ)
    simp_rw [hterm, ← Finset.sum_filter]
    let I₀ := (y ⟨n, Finset.mem_Iic.mpr le_rfl⟩).val
    have _ : Finite ↥(ℐ (n + 2) ∩ Set.powerset I₀) :=
      ((hℐ.finite (n + 2)).inter_of_left _).to_subtype
    have _ : Fintype ↥(ℐ (n + 2) ∩ Set.powerset I₀) := Fintype.ofFinite _
    let e : (Finset.univ.filter fun J : SNSNode ℐ (n + 1) ↦ J.val ⊆ I₀) ≃
        ↥(ℐ (n + 2) ∩ Set.powerset I₀) :=
      { toFun := fun J ↦ ⟨J.1.val, J.1.mem, (Finset.mem_filter.mp J.2).2⟩
        invFun := fun J ↦ ⟨⟨J.1, J.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Finset.sum_coe_sort]
    rw [Fintype.sum_equiv e (fun J ↦ ENNReal.ofReal (p (n + 2) J.1.val))
      (fun J ↦ ENNReal.ofReal (p (n + 2) J.1)) (fun _ ↦ rfl)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun J _ ↦ hp_nonneg (n + 2) J.1)]
    have hchild_eq := hp_child (n + 1) (Nat.succ_pos n) I₀ (y ⟨n, Finset.mem_Iic.mpr le_rfl⟩).mem
    rw [tsum_fintype] at hchild_eq
    rw [← hchild_eq,
      snsPrefixMeasure_apply_singleton_of_isNestedPrefix hℐ p hp_nonneg hp_sum hynest]
  · have hzero : ∀ x,
        Preorder.frestrictLe₂ (π := fun i : ℕ ↦ SNSNode ℐ i) n.le_succ x = y →
          ¬ IsNestedPrefix (n + 1) x := fun x hxy hnest ↦ by
      apply hynest
      intro i hi
      have h1 := hnest i (hi.trans n.le_succ)
      have heq1 := congr_fun hxy ⟨i + 1, Finset.mem_Iic.mpr hi⟩
      have heq0 := congr_fun hxy ⟨i, Finset.mem_Iic.mpr (Nat.le_of_succ_le hi)⟩
      dsimp only [Preorder.frestrictLe₂_apply] at heq1 heq0
      rwa [← heq1, ← heq0]
    rw [Finset.sum_eq_zero fun x hx ↦
      snsPrefixMeasure_apply_singleton_of_not_isNestedPrefix hℐ p hp_nonneg hp_sum
        (hzero x (Finset.mem_filter.mp hx).2),
      snsPrefixMeasure_apply_singleton_of_not_isNestedPrefix hℐ p hp_nonneg hp_sum hynest]

/-- **Ultrafilter cluster weights** for a separated nested structure satisfying uniform
descendant comparability: produces coherent weights $p(m, I) \in [0, 1]$ summing to $1$ on each
level and bounded above by $C' / \#\mathcal{I}_m$. -/
theorem exists_sns_ultrafilter_weights {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ)
    (hvol : ∀ n : ℕ, 1 ≤ n → ∀ J ∈ ℐ n, 0 < (volume J).toReal)
    {C' : ℝ}
    (hbal : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∀ I ∈ ℐ n, ∀ I' ∈ ℐ n,
      ((ℐ (n + k) ∩ Set.powerset I).ncard : ℝ) ≤
        C' * ((ℐ (n + k) ∩ Set.powerset I').ncard : ℝ)) :
    ∃ p : ℕ → Set ℝ → ℝ,
      (∀ m I, 0 ≤ p m I) ∧
      (∀ m, 1 ≤ m → ∑' I : ↥(ℐ m), p m I.1 = 1) ∧
      (∀ m, 1 ≤ m → ∀ I ∈ ℐ m,
        p m I = ∑' J : ↥(ℐ (m + 1) ∩ Set.powerset I), p (m + 1) J.1) ∧
      (∀ m, 1 ≤ m → ∀ I ∈ ℐ m, p m I ≤ C' / ((ℐ m).ncard : ℝ)) := by
  classical
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let pk : ℕ → ℕ → Set ℝ → ℝ := fun k _ I ↦
    ((ℐ (k + 1) ∩ Set.powerset I).ncard : ℝ) / ((ℐ (k + 1)).ncard : ℝ)
  have hpk_mem : ∀ k m I, pk k m I ∈ Set.Icc (0 : ℝ) 1 := fun k m I ↦ by
    have hcard_pos : (0 : ℝ) < ((ℐ (k + 1)).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos (hℐ.finite (k + 1))).mpr (hℐ.nonempty (k + 1))
    have hsub_le : ((ℐ (k + 1) ∩ Set.powerset I).ncard : ℝ) ≤ ((ℐ (k + 1)).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left (hℐ.finite (k + 1))
    exact ⟨div_nonneg (Nat.cast_nonneg _) hcard_pos.le, (div_le_one hcard_pos).mpr hsub_le⟩
  have hp_ex : ∀ m I, ∃ x ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun k ↦ pk k m I) 𝒰 (𝓝 x) :=
    fun m I ↦ isCompact_Icc.ultrafilter_le_nhds (𝒰.map (fun k ↦ pk k m I)) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact Filter.univ_mem' fun k ↦ hpk_mem k m I)
  let p : ℕ → Set ℝ → ℝ := fun m I ↦ (hp_ex m I).choose
  have hp_mem : ∀ m I, p m I ∈ Set.Icc (0 : ℝ) 1 := fun m I ↦ (hp_ex m I).choose_spec.1
  have hp_tend : ∀ m I, Tendsto (fun k ↦ pk k m I) 𝒰 (𝓝 (p m I)) :=
    fun m I ↦ (hp_ex m I).choose_spec.2
  refine ⟨p, fun m I ↦ (hp_mem m I).1, ?_, ?_, ?_⟩
  · intro m _
    have _ : Finite ↥(ℐ m) := (hℐ.finite m).to_subtype
    have _ : Fintype ↥(ℐ m) := Fintype.ofFinite _
    rw [tsum_fintype]
    have ht1 : Tendsto (fun k ↦ ∑ I : ↥(ℐ m), pk k m I.1) 𝒰 (𝓝 (∑ I : ↥(ℐ m), p m I.1)) :=
      tendsto_finsetSum _ fun I _ ↦ hp_tend m I.1
    have hev_eq : ∀ᶠ k in 𝒰, ∑ I : ↥(ℐ m), pk k m I.1 = 1 := by
      refine h𝒰_le (eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩)
      have hcard_pos : (0 : ℝ) < ((ℐ (k + 1)).ncard : ℝ) := by
        exact_mod_cast (Set.ncard_pos (hℐ.finite (k + 1))).mpr (hℐ.nonempty (k + 1))
      have hsum_nat := sum_ncard_powerset_eq hℐ hvol (hk.trans (Nat.le_succ k))
      rw [tsum_fintype] at hsum_nat
      have hsum_real : ∑ I : ↥(ℐ m), ((ℐ (k + 1) ∩ Set.powerset I.1).ncard : ℝ) =
          ((ℐ (k + 1)).ncard : ℝ) := by exact_mod_cast hsum_nat
      simp_rw [pk, ← Finset.sum_div, hsum_real, div_self hcard_pos.ne']
    exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.symm))
  · intro m _ I hI
    have _ : Finite ↥(ℐ (m + 1) ∩ Set.powerset I) :=
      ((hℐ.finite (m + 1)).inter_of_left _).to_subtype
    have _ : Fintype ↥(ℐ (m + 1) ∩ Set.powerset I) := Fintype.ofFinite _
    rw [tsum_fintype]
    have ht1 : Tendsto (fun k ↦ pk k m I) 𝒰 (𝓝 (p m I)) := hp_tend m I
    have ht2 : Tendsto (fun k ↦ ∑ J : ↥(ℐ (m + 1) ∩ Set.powerset I), pk k (m + 1) J.1) 𝒰
        (𝓝 (∑ J : ↥(ℐ (m + 1) ∩ Set.powerset I), p (m + 1) J.1)) :=
      tendsto_finsetSum _ fun J _ ↦ hp_tend (m + 1) J.1
    have hev_eq : ∀ᶠ k in 𝒰,
        pk k m I = ∑ J : ↥(ℐ (m + 1) ∩ Set.powerset I), pk k (m + 1) J.1 := by
      refine h𝒰_le (eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩)
      have hsum_nat := sum_ncard_powerset_child_eq hℐ hvol (Nat.succ_le_succ hk) hI
      rw [tsum_fintype] at hsum_nat
      have hsum_real :
          ∑ J : ↥(ℐ (m + 1) ∩ Set.powerset I), ((ℐ (k + 1) ∩ Set.powerset J.1).ncard : ℝ) =
          ((ℐ (k + 1) ∩ Set.powerset I).ncard : ℝ) := by exact_mod_cast hsum_nat
      simp_rw [pk, ← Finset.sum_div, hsum_real]
    exact tendsto_nhds_unique ht1 (ht2.congr' (hev_eq.mono fun _ h ↦ h.symm))
  · intro m hm I hI
    have hev_le : ∀ᶠ k in 𝒰, pk k m I ≤ C' / ((ℐ m).ncard : ℝ) := by
      refine h𝒰_le (eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩)
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
      have hkm : k + 1 = m + (r + 1) := by omega
      have hcard_m_pos : (0 : ℝ) < ((ℐ m).ncard : ℝ) := by
        exact_mod_cast (Set.ncard_pos (hℐ.finite m)).mpr (hℐ.nonempty m)
      have hcard_k_pos : (0 : ℝ) < ((ℐ (k + 1)).ncard : ℝ) := by
        exact_mod_cast (Set.ncard_pos (hℐ.finite (k + 1))).mpr (hℐ.nonempty (k + 1))
      have _ : Finite ↥(ℐ m) := (hℐ.finite m).to_subtype
      have _ : Fintype ↥(ℐ m) := Fintype.ofFinite _
      have hsum_nat := sum_ncard_powerset_eq hℐ hvol (hk.trans (Nat.le_succ k))
      rw [tsum_fintype] at hsum_nat
      have hsum_real : ∑ I' : ↥(ℐ m), ((ℐ (k + 1) ∩ Set.powerset I'.1).ncard : ℝ) =
          ((ℐ (k + 1)).ncard : ℝ) := by exact_mod_cast hsum_nat
      have hbal_sum : ((ℐ m).ncard : ℝ) * ((ℐ (k + 1) ∩ Set.powerset I).ncard : ℝ) ≤
          C' * ((ℐ (k + 1)).ncard : ℝ) := by
        calc
          ((ℐ m).ncard : ℝ) * ((ℐ (k + 1) ∩ Set.powerset I).ncard : ℝ)
              = ∑ _I' : ↥(ℐ m), ((ℐ (k + 1) ∩ Set.powerset I).ncard : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_def]
          _ ≤ ∑ I' : ↥(ℐ m), C' * ((ℐ (k + 1) ∩ Set.powerset I'.1).ncard : ℝ) := by
            refine Finset.sum_le_sum fun I' _ ↦ ?_
            rw [hkm]
            exact hbal m (r + 1) hm (Nat.succ_pos r) I hI I'.1 I'.2
          _ = C' * ∑ I' : ↥(ℐ m), ((ℐ (k + 1) ∩ Set.powerset I'.1).ncard : ℝ) := by
            rw [← Finset.mul_sum]
          _ = C' * ((ℐ (k + 1)).ncard : ℝ) := by rw [hsum_real]
      dsimp only [pk]
      rw [div_le_div_iff₀ hcard_k_pos hcard_m_pos, mul_comm]
      exact hbal_sum
    exact le_of_tendsto (hp_tend m I) hev_le

private def snsNestedOrbit (ℐ : ℕ → Set (Set ℝ)) : Set (∀ n : ℕ, SNSNode ℐ n) :=
  {ω | ∀ n : ℕ, (ω (n + 1)).val ⊆ (ω n).val}

private lemma measurableSet_snsNestedOrbit {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) :
    MeasurableSet (snsNestedOrbit ℐ) := by
  have _ : ∀ m, Finite (SNSNode ℐ m) := finite_snsNode hℐ
  have _ : ∀ m, Countable (SNSNode ℐ m) := fun _ ↦ Finite.to_countable
  have hset : snsNestedOrbit ℐ =
      ⋂ n : ℕ, {ω : ∀ i : ℕ, SNSNode ℐ i | (ω (n + 1)).val ⊆ (ω n).val} := by
    ext ω; simp [snsNestedOrbit]
  rw [hset]
  refine MeasurableSet.iInter fun n ↦ ?_
  let B : Set (∀ i : Finset.Iic (n + 1), SNSNode ℐ i.1) :=
    {z | (z ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).val ⊆
      (z ⟨n, Finset.mem_Iic.mpr n.le_succ⟩).val}
  exact (Preorder.measurable_frestrictLe (X := SNSNode ℐ) (n + 1))
    (DiscreteMeasurableSpace.forall_measurableSet B)

private noncomputable def snsTreeLimit (ℐ : ℕ → Set (Set ℝ))
    (ω : ∀ n : ℕ, SNSNode ℐ n) : ℝ := by
  classical
  exact if ω ∈ snsNestedOrbit ℐ then ⨆ n : ℕ, sInf (ω n).val else 0

private lemma measurable_snsTreeLimit {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) : Measurable (snsTreeLimit ℐ) := by
  classical
  let g : ℕ → (∀ n : ℕ, SNSNode ℐ n) → ℝ := fun n ω ↦
    if ω ∈ snsNestedOrbit ℐ then sInf (ω n).val else 0
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    Measurable.ite (measurableSet_snsNestedOrbit hℐ)
      ((Measurable.of_discrete (f := fun z : SNSNode ℐ n ↦ sInf z.val)).comp
        (measurable_pi_apply n))
      measurable_const
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ snsNestedOrbit ℐ
  · simp only [g, snsTreeLimit, hω, ↓reduceIte]
    have hmono : Monotone (fun n ↦ sInf (ω n).val) := monotone_nat_of_le_succ fun n ↦ by
      obtain ⟨a₁, b₁, hab₁, heq₁⟩ := hℐ.exists_Icc (n + 1) (ω n).mem
      obtain ⟨a₂, b₂, hab₂, heq₂⟩ := hℐ.exists_Icc (n + 2) (ω (n + 1)).mem
      have hsub : Set.Icc a₂ b₂ ⊆ Set.Icc a₁ b₁ := by rw [← heq₁, ← heq₂]; exact hω n
      have ha₁₂ : a₁ ≤ a₂ := ((Set.Icc_subset_Icc_iff hab₂).mp hsub).1
      rwa [heq₁, heq₂, csInf_Icc hab₁, csInf_Icc hab₂]
    have hbdd_above : BddAbove (Set.range fun n ↦ sInf (ω n).val) := by
      refine ⟨sSup (ω 0).val, Set.forall_mem_range.mpr fun n ↦ ?_⟩
      have hsub_0 : (ω n).val ⊆ (ω 0).val := by
        induction n with
        | zero => exact Subset.rfl
        | succ n ih => exact (hω n).trans ih
      obtain ⟨a₀, b₀, hab₀, heq₀⟩ := hℐ.exists_Icc 1 (ω 0).mem
      obtain ⟨an, bn, habn, heqn⟩ := hℐ.exists_Icc (n + 1) (ω n).mem
      rw [heq₀, heqn] at hsub_0
      have hle_b := ((Set.Icc_subset_Icc_iff habn).mp hsub_0).2
      rw [heqn, heq₀, csInf_Icc habn, csSup_Icc hab₀]
      exact habn.trans hle_b
    exact tendsto_atTop_ciSup hmono hbdd_above
  · simp only [g, snsTreeLimit, hω, ↓reduceIte]
    exact tendsto_const_nhds

private lemma snsTreeLimit_mem {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) {ω : ∀ n : ℕ, SNSNode ℐ n}
    (hω : ω ∈ snsNestedOrbit ℐ) (n : ℕ) : snsTreeLimit ℐ ω ∈ (ω n).val := by
  classical
  simp only [snsTreeLimit, hω, ↓reduceIte]
  let a : ℕ → ℝ := fun k ↦ sInf (ω k).val
  let b : ℕ → ℝ := fun k ↦ sSup (ω k).val
  have hab : ∀ k, a k ≤ b k := fun k ↦ (hℐ.eq_Icc_sInf_sSup (ω k).mem).1
  have ha_mono : ∀ k, a k ≤ a (k + 1) := fun k ↦ by
    have hk1 := hℐ.eq_Icc_sInf_sSup (ω k).mem
    have hk2 := hℐ.eq_Icc_sInf_sSup (ω (k + 1)).mem
    have hsub := hω k
    rw [hk1.2, hk2.2, Set.Icc_subset_Icc_iff hk2.1] at hsub
    exact hsub.1
  have hb_anti : ∀ k, b (k + 1) ≤ b k := fun k ↦ by
    have hk1 := hℐ.eq_Icc_sInf_sSup (ω k).mem
    have hk2 := hℐ.eq_Icc_sInf_sSup (ω (k + 1)).mem
    have hsub := hω k
    rw [hk1.2, hk2.2, Set.Icc_subset_Icc_iff hk2.1] at hsub
    exact hsub.2
  have hmem_icc := Dynamics.iSup_mem_Icc_of_nested hab ha_mono hb_anti n
  rwa [← (hℐ.eq_Icc_sInf_sSup (ω n).mem).2] at hmem_icc

/-- **Projective-limit pushforward measure** on $E(\mathcal{I})$ from coherent level weights
$p(m, I) \le C' / \#\mathcal{I}_m$: yields a Borel measure $\mu$ giving positive mass to
$E(\mathcal{I})$ and satisfying $\mu(U) \le 2 C' / \#\mathcal{I}_m$ whenever
$\mathrm{ediam}(U) < \delta \le \min_{I \in \mathcal{I}_m} \mathcal{L}^1(I)$. -/
theorem exists_sns_pushforward_measure {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (p : ℕ → Set ℝ → ℝ)
    (hp_nonneg : ∀ m I, 0 ≤ p m I)
    (hp_sum : ∀ m, 1 ≤ m → ∑' I : ↥(ℐ m), p m I.1 = 1)
    (hp_child : ∀ m, 1 ≤ m → ∀ I ∈ ℐ m,
      p m I = ∑' J : ↥(ℐ (m + 1) ∩ Set.powerset I), p (m + 1) J.1)
    {C' : ℝ} (hp_le : ∀ m, 1 ≤ m → ∀ I ∈ ℐ m, p m I ≤ C' / ((ℐ m).ncard : ℝ)) :
    ∃ μ : Measure ℝ, μ (snsLimitSet ℐ) ≠ 0 ∧
      ∀ (U : Set ℝ) (m : ℕ) (δ : ℝ), 1 ≤ m → 0 < δ →
        (∀ I ∈ ℐ m, δ ≤ (volume I).toReal) →
        Metric.ediam U < ENNReal.ofReal δ →
        μ U ≤ 2 * ENNReal.ofReal (C' / ((ℐ m).ncard : ℝ)) := by
  classical
  have _ : ∀ n, Finite (SNSNode ℐ n) := finite_snsNode hℐ
  have _ : ∀ n, Countable (SNSNode ℐ n) := fun _ ↦ Finite.to_countable
  have _ : ∀ n, StandardBorelSpace (SNSNode ℐ (n + 1)) := fun _ ↦ inferInstance
  have _ : ∀ n, IsProbabilityMeasure (snsPrefixMeasure hℐ p hp_nonneg hp_sum n) :=
    snsPrefixMeasure_isProbabilityMeasure hℐ p hp_nonneg hp_sum
  obtain ⟨ν, _, hν_proj⟩ :=
    TauCeti.Measure.exists_map_frestrictLe_eq (X := SNSNode ℐ)
      (snsPrefixMeasure hℐ p hp_nonneg hp_sum)
      (snsPrefixMeasure_coherent hℐ p hp_nonneg hp_sum hp_child)
  let Ω_nest := snsNestedOrbit ℐ
  have hΩ_meas : MeasurableSet Ω_nest := measurableSet_snsNestedOrbit hℐ
  have hΩ_compl : ν Ω_nestᶜ = 0 := by
    have hcompl : Ω_nestᶜ =
        ⋃ n : ℕ, {ω : ∀ i : ℕ, SNSNode ℐ i | ¬ (ω (n + 1)).val ⊆ (ω n).val} := by
      ext ω; simp [Ω_nest, snsNestedOrbit]
    rw [hcompl, measure_iUnion_null_iff]
    intro n
    let B : Set (∀ i : Finset.Iic (n + 1), SNSNode ℐ i.1) :=
      {z | ¬ (z ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).val ⊆
        (z ⟨n, Finset.mem_Iic.mpr n.le_succ⟩).val}
    have hB_meas : MeasurableSet B := DiscreteMeasurableSpace.forall_measurableSet B
    have hpre : {ω : ∀ i : ℕ, SNSNode ℐ i | ¬ (ω (n + 1)).val ⊆ (ω n).val} =
        Preorder.frestrictLe (π := SNSNode ℐ) (n + 1) ⁻¹' B := rfl
    rw [hpre, ← Measure.map_apply (Preorder.measurable_frestrictLe (n + 1)) hB_meas,
      hν_proj (n + 1)]
    have _ : Fintype (∀ i : Finset.Iic (n + 1), SNSNode ℐ i.1) := Fintype.ofFinite _
    rw [show B = ↑(Finset.univ.filter (· ∈ B)) from by ext z; simp,
      measure_coe_finset_eq_sum_singleton]
    refine Finset.sum_eq_zero fun z hz ↦
      snsPrefixMeasure_apply_singleton_of_not_isNestedPrefix hℐ p hp_nonneg hp_sum fun hnest ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, B] at hz
    exact hz (hnest n le_rfl)
  let f := snsTreeLimit ℐ
  have hf_meas : Measurable f := measurable_snsTreeLimit hℐ
  have hf_mem : ∀ ω ∈ Ω_nest, ∀ n : ℕ, f ω ∈ (ω n).val := fun ω hω n ↦
    snsTreeLimit_mem hℐ hω n
  have hf_limit : ∀ ω ∈ Ω_nest, f ω ∈ snsLimitSet ℐ := fun ω hω ↦ by
    rw [snsLimitSet_eq_iInter_succ hℐ, Set.mem_iInter]
    intro n
    exact Set.mem_biUnion (ω n).mem (hf_mem ω hω n)
  refine ⟨ν.map f, ?_, fun U m δ hm hδ hlen hU ↦ ?_⟩
  · rw [Measure.map_apply hf_meas (isCompact_snsLimitSet hℐ).isClosed.measurableSet]
    have hν_nest : ν Ω_nest = 1 := by
      have hadd := measure_add_measure_compl hΩ_meas (μ := ν)
      rw [hΩ_compl, add_zero, measure_univ] at hadd
      exact hadd
    have h1 : (ν (f ⁻¹' snsLimitSet ℐ)) = 1 := le_antisymm
      ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      (hν_nest ▸ measure_mono fun ω hω ↦ hf_limit ω hω)
    rw [h1]; exact one_ne_zero
  · let V := closure U
    have hV_diam : Metric.ediam V < ENNReal.ofReal δ := by rwa [Metric.ediam_closure]
    have hle_V : (ν.map f) U ≤ ν (f ⁻¹' V ∩ Ω_nest) := by
      calc
        (ν.map f) U ≤ (ν.map f) V := measure_mono subset_closure
        _ = ν (f ⁻¹' V) := Measure.map_apply hf_meas isClosed_closure.measurableSet
        _ ≤ ν (f ⁻¹' V ∩ Ω_nest) + ν Ω_nestᶜ := by
          refine (measure_mono ?_).trans (measure_union_le _ _)
          intro ω hω
          by_cases hωn : ω ∈ Ω_nest
          · exact Or.inl ⟨hω, hωn⟩
          · exact Or.inr hωn
        _ = ν (f ⁻¹' V ∩ Ω_nest) := by rw [hΩ_compl, add_zero]
    let k := m - 1
    have hk1 : k + 1 = m := Nat.sub_add_cancel hm
    let H := (hℐ.finite m).toFinset.filter fun I ↦ (V ∩ I).Nonempty
    have hH_card : H.card ≤ 2 := by
      have hncard := card_sns_inter_le_two hℐ hδ hlen hV_diam
      rwa [← Set.ncard_coe_finset H, show (H : Set (Set ℝ)) = {I ∈ ℐ m | (V ∩ I).Nonempty} by
        ext I; simp [H]]
    have hcov : f ⁻¹' V ∩ Ω_nest ⊆ ⋃ I ∈ H, {ω : ∀ j : ℕ, SNSNode ℐ j | (ω k).val = I} := by
      intro ω ⟨hωV, hωn⟩
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
        (hk1 ▸ (ω k).mem), f ω, hωV, hf_mem ω hωn k⟩) rfl
    have hnode_meas : ∀ I ∈ ℐ m,
        ν {ω : ∀ j : ℕ, SNSNode ℐ j | (ω k).val = I} = ENNReal.ofReal (p m I) := fun I hI ↦ by
      let J : SNSNode ℐ k := ⟨I, hk1 ▸ hI⟩
      let A : Set (∀ i : Finset.Iic k, SNSNode ℐ i.1) :=
        {y | y ⟨k, Finset.mem_Iic.mpr le_rfl⟩ = J}
      have hA_meas : MeasurableSet A := DiscreteMeasurableSpace.forall_measurableSet A
      have hpre : {ω : ∀ j : ℕ, SNSNode ℐ j | (ω k).val = I} =
          Preorder.frestrictLe (π := SNSNode ℐ) k ⁻¹' A := by
        ext ω; simp [A, J, SNSNode.ext_iff]
      rw [hpre, ← Measure.map_apply (Preorder.measurable_frestrictLe k) hA_meas, hν_proj k]
      have _ : Fintype (∀ i : Finset.Iic k, SNSNode ℐ i.1) := Fintype.ofFinite _
      rw [show A = ↑(Finset.univ.filter (· ∈ A)) from by ext y; simp,
        measure_coe_finset_eq_sum_singleton]
      have hlift_mem : liftPrefix hℐ k J ∈ Finset.univ.filter (· ∈ A) := by
        simp [A, liftPrefix_last]
      rw [Finset.sum_eq_single (liftPrefix hℐ k J)]
      · rw [snsPrefixMeasure_apply_singleton_of_isNestedPrefix hℐ p hp_nonneg hp_sum
          (isNestedPrefix_liftPrefix hℐ k J), liftPrefix_last, hk1]
      · intro y hyA hyne
        exact snsPrefixMeasure_apply_singleton_of_not_isNestedPrefix hℐ p hp_nonneg hp_sum
          fun hnest ↦ by
            have hyA' : y ⟨k, Finset.mem_Iic.mpr le_rfl⟩ = J := by simpa [A] using hyA
            exact hyne ((eq_liftPrefix_of_isNestedPrefix hℐ k y hnest).trans (by rw [hyA']))
      · intro hnot; exact absurd hlift_mem hnot
    calc
      (ν.map f) U ≤ ν (f ⁻¹' V ∩ Ω_nest) := hle_V
      _ ≤ ν (⋃ I ∈ H, {ω : ∀ j : ℕ, SNSNode ℐ j | (ω k).val = I}) := measure_mono hcov
      _ ≤ ∑ I ∈ H, ν {ω : ∀ j : ℕ, SNSNode ℐ j | (ω k).val = I} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _I ∈ H, ENNReal.ofReal (C' / ((ℐ m).ncard : ℝ)) := by
        refine Finset.sum_le_sum fun I hI ↦ ?_
        have hIm : I ∈ ℐ m := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hI).1
        rw [hnode_meas I hIm]
        exact ENNReal.ofReal_le_ofReal (hp_le m hm I hIm)
      _ = (H.card : ℝ≥0∞) * ENNReal.ofReal (C' / ((ℐ m).ncard : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ENNReal.ofReal (C' / ((ℐ m).ncard : ℝ)) := by
        gcongr; exact_mod_cast hH_card


end MeasureTheory
