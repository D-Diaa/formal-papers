module

public import PaperLib.RepresentationTheory.BanachPropertyT.SuperExpander
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Ahlfors Regularity, Length-Chain Spaces, and Warped Cone Graph Discretizations

This module defines Ahlfors `α`-regularity (`BanachPropertyT.IsAhlforsRegular`) and length-chain
metric spaces (`BanachPropertyT.IsLengthChainSpace`) together with positive and negative witnesses,
and constructs maximal separated nets, Borel Voronoi partitions, and bounded-degree warped cone
graphs (`BanachPropertyT.warpedConeGraph`) admitting uniform `(4, 1)`-quasi-isometries from
warped cones over compact length-chain spaces.

## Main declarations

- **Geometric & measure-theoretic predicates**:
  `BanachPropertyT.IsAhlforsRegular`, `BanachPropertyT.isAhlforsRegular_def`,
  `BanachPropertyT.isAhlforsRegular_iff`,
  `BanachPropertyT.isAhlforsRegular_volume_unitInterval`,
  `BanachPropertyT.not_isAhlforsRegular_dirac_unitInterval`,
  `BanachPropertyT.not_isAhlforsRegular_punit`,
  `BanachPropertyT.IsLengthChainSpace`, `BanachPropertyT.isLengthChainSpace_def`,
  `BanachPropertyT.isLengthChainSpace_iff`,
  `BanachPropertyT.isLengthChainSpace_of_convex`,
  `BanachPropertyT.isLengthChainSpace_unitInterval`,
  `BanachPropertyT.not_isLengthChainSpace_of_discreteTopology`,
  `BanachPropertyT.not_isLengthChainSpace_int`,
  `BanachPropertyT.discreteBoolMetric`,
  `BanachPropertyT.not_isLengthChainSpace_bool`.
- **Separated nets, Voronoi partitions, and warped cone graphs**:
  `BanachPropertyT.exists_maximal_separated_net`,
  `BanachPropertyT.voronoiCell`, `BanachPropertyT.voronoiAssign`,
  `BanachPropertyT.voronoiAssign_eq_iff`,
  `BanachPropertyT.measurableSet_voronoiCell`,
  `BanachPropertyT.voronoiCell_subset_ball`,
  `BanachPropertyT.voronoiCell_pairwiseDisjoint`,
  `BanachPropertyT.sum_voronoiCell_measure_eq_one`,
  `BanachPropertyT.voronoi_ahlfors_bounds`,
  `BanachPropertyT.warpedConeGraph`, `BanachPropertyT.warpedConeGraph_def`,
  `BanachPropertyT.warpedConeGraph_adj`,
  `BanachPropertyT.degree_warpedConeGraph_le`,
  `BanachPropertyT.warpedConeGraph_connected_and_qi`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace BanachPropertyT

universe u v w


section GeometricPredicates

/-- A measure `μ` on a pseudometric space `M` is *Ahlfors `α`-regular* if `0 < α`,
`0 < Metric.diam (Set.univ : Set M)`, and there exist `0 < c₁` and `0 < c₂` such that every open
ball `Metric.ball x r` with `0 < r ≤ Metric.diam (Set.univ : Set M)` has finite measure satisfying
`c₁ * r ^ α ≤ (μ (Metric.ball x r)).toReal ≤ c₂ * r ^ α`. -/
@[expose] def IsAhlforsRegular {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (α : ℝ) : Prop :=
  0 < α ∧ 0 < Metric.diam (Set.univ : Set M) ∧
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (x : M) (r : ℝ), 0 < r → r ≤ Metric.diam (Set.univ : Set M) →
        μ (Metric.ball x r) ≠ ⊤ ∧
          c₁ * r ^ α ≤ (μ (Metric.ball x r)).toReal ∧
          (μ (Metric.ball x r)).toReal ≤ c₂ * r ^ α

theorem isAhlforsRegular_def {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (α : ℝ) :
    IsAhlforsRegular μ α =
      (0 < α ∧ 0 < Metric.diam (Set.univ : Set M) ∧
        ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
          ∀ (x : M) (r : ℝ), 0 < r → r ≤ Metric.diam (Set.univ : Set M) →
            μ (Metric.ball x r) ≠ ⊤ ∧
              c₁ * r ^ α ≤ (μ (Metric.ball x r)).toReal ∧
              (μ (Metric.ball x r)).toReal ≤ c₂ * r ^ α) := by rfl

@[simp, grind =]
theorem isAhlforsRegular_iff {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (α : ℝ) :
    IsAhlforsRegular μ α ↔
      0 < α ∧ 0 < Metric.diam (Set.univ : Set M) ∧
        ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
          ∀ (x : M) (r : ℝ), 0 < r → r ≤ Metric.diam (Set.univ : Set M) →
            μ (Metric.ball x r) ≠ ⊤ ∧
              c₁ * r ^ α ≤ (μ (Metric.ball x r)).toReal ∧
              (μ (Metric.ball x r)).toReal ≤ c₂ * r ^ α := by rfl

private lemma diam_univ_unitInterval : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ ?_) ?_
  · rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.2, b.2.1]⟩
  · let p0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩; let p1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    have h01 : dist p0 p1 = 1 := by simp [p0, p1, Subtype.dist_eq, Real.dist_eq]
    linarith [Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (Set.mem_univ p0) (Set.mem_univ p1)]

/-- Positive `[Nontrivial]` witness: restricted Lebesgue measure on `Set.Icc (0 : ℝ) 1` is Ahlfors
`1`-regular. -/
theorem isAhlforsRegular_volume_unitInterval :
    IsAhlforsRegular (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) 1 := by
  refine ⟨zero_lt_one, by rw [diam_univ_unitInterval]; exact zero_lt_one,
    1 / 2, 2, by norm_num, by norm_num, fun x r hr hrD ↦ ?_⟩
  rw [diam_univ_unitInterval] at hrD
  set a : ℝ := max 0 (x.1 - r); set b : ℝ := min 1 (x.1 + r)
  have hab : a ≤ b := max_le (le_min zero_le_one (by linarith [x.2.1]))
    (le_min (by linarith [x.2.2]) (by linarith))
  have hsub1 : Set.Ioo a b ⊆ Subtype.val '' Metric.ball x r := fun t ht ↦
    ⟨⟨t, (le_max_left _ _).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩, by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right 0 (x.1 - r)).trans_lt ht.1],
        by linarith [ht.2.trans_le (min_le_right 1 (x.1 + r))]⟩, rfl⟩
  have hsub2 : Subtype.val '' Metric.ball x r ⊆ Set.Icc a b := by
    rintro _ ⟨y, hy, rfl⟩; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hy
    exact ⟨max_le y.2.1 (by linarith), le_min y.2.2 (by linarith)⟩
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have hmeas : Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume (Metric.ball x r) =
      ENNReal.ofReal (b - a) := by
    rw [Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _
      Metric.isOpen_ball.measurableSet]
    exact le_antisymm ((measure_mono hsub2).trans_eq Real.volume_Icc)
      (Real.volume_Ioo.symm.trans_le (measure_mono hsub1))
  rw [hmeas, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), Real.rpow_one]
  refine ⟨ENNReal.ofReal_ne_top, ?_, by
    linarith [le_max_right 0 (x.1 - r), min_le_right 1 (x.1 + r)]⟩
  by_cases hx : x.1 ≤ 1 / 2
  · linarith [le_min (by linarith : x.1 + r / 2 ≤ 1) (by linarith : x.1 + r / 2 ≤ x.1 + r),
      max_le x.2.1 (by linarith : x.1 - r ≤ x.1)]
  · linarith [max_le (by linarith : 0 ≤ x.1 - r / 2) (by linarith : x.1 - r ≤ x.1 - r / 2),
      le_min x.2.2 (by linarith : x.1 ≤ x.1 + r)]

/-- Negative `[Nontrivial]` witness: no Dirac measure on `Set.Icc (0 : ℝ) 1` is Ahlfors regular for
any exponent `α`. -/
theorem not_isAhlforsRegular_dirac_unitInterval (x₀ : Set.Icc (0 : ℝ) 1) (α : ℝ) :
    ¬ IsAhlforsRegular (Measure.dirac x₀) α := by
  rintro ⟨_, _, c₁, _, hc₁, _, hball⟩
  let y : Set.Icc (0 : ℝ) 1 := if x₀.1 ≤ 1 / 2 then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩
  have hdist : (1 / 2 : ℝ) ≤ dist x₀ y := by
    rw [Subtype.dist_eq, Real.dist_eq]; dsimp only [y]; split_ifs with h
    · rw [abs_of_nonpos (by linarith [x₀.2.2])]; linarith
    · rw [show (⟨0, _⟩ : Set.Icc (0 : ℝ) 1).1 = 0 from rfl, sub_zero, abs_of_nonneg x₀.2.1]
      linarith
  have hlow := (hball y (1 / 4) (by norm_num) (by rw [diam_univ_unitInterval]; norm_num)).2.1
  have hnot : x₀ ∉ Metric.ball y (1 / 4) := by rw [Metric.mem_ball]; linarith
  rw [Measure.dirac_apply' x₀ Metric.isOpen_ball.measurableSet, Set.indicator_of_notMem hnot,
    ENNReal.toReal_zero] at hlow
  linarith [mul_pos hc₁ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4) α)]

/-- Negative witness on `PUnit`: no measure on `PUnit` is Ahlfors regular. -/
theorem not_isAhlforsRegular_punit (μ : Measure PUnit) (α : ℝ) : ¬ IsAhlforsRegular μ α := by
  rintro ⟨_, hD, _⟩
  linarith [Metric.diam_subsingleton
    (Set.subsingleton_of_subsingleton : Set.Subsingleton (Set.univ : Set PUnit))]

/-- A pseudometric space `M` is a *length-chain space* if for any two points `x, y : M` and any
mesh size `δ > 0`, there is a finite chain `x = z 0, ..., z m = y` with each step of length at most
`δ` and total chain length at most `dist x y + δ`. -/
@[expose] def IsLengthChainSpace (M : Type*) [PseudoMetricSpace M] : Prop :=
  ∀ (x y : M) (δ : ℝ), 0 < δ →
    ∃ (m : ℕ) (z : Fin (m + 1) → M),
      z 0 = x ∧ z (Fin.last m) = y ∧
        (∀ k : Fin m, dist (z k.castSucc) (z k.succ) ≤ δ) ∧
        (∑ k : Fin m, dist (z k.castSucc) (z k.succ)) ≤ dist x y + δ

theorem isLengthChainSpace_def (M : Type*) [PseudoMetricSpace M] :
    IsLengthChainSpace M =
      ∀ (x y : M) (δ : ℝ), 0 < δ →
        ∃ (m : ℕ) (z : Fin (m + 1) → M),
          z 0 = x ∧ z (Fin.last m) = y ∧
            (∀ k : Fin m, dist (z k.castSucc) (z k.succ) ≤ δ) ∧
            (∑ k : Fin m, dist (z k.castSucc) (z k.succ)) ≤ dist x y + δ := by rfl

@[simp, grind =]
theorem isLengthChainSpace_iff (M : Type*) [PseudoMetricSpace M] :
    IsLengthChainSpace M ↔
      ∀ (x y : M) (δ : ℝ), 0 < δ →
        ∃ (m : ℕ) (z : Fin (m + 1) → M),
          z 0 = x ∧ z (Fin.last m) = y ∧
            (∀ k : Fin m, dist (z k.castSucc) (z k.succ) ≤ δ) ∧
            (∑ k : Fin m, dist (z k.castSucc) (z k.succ)) ≤ dist x y + δ := by rfl

/-- Positive witness: every convex subset of a real normed space is a length-chain space. -/
theorem isLengthChainSpace_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : IsLengthChainSpace s := by
  intro x y δ hδ; obtain ⟨m₀, hm₀⟩ := exists_nat_gt (dist x y / δ)
  let m : ℕ := m₀ + 1; have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt : (m₀ : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self m₀
  have hm_bound : dist x y / (m : ℝ) ≤ δ :=
    (div_le_iff₀ hm_pos).mpr (by linarith [(div_lt_iff₀ hδ).mp (hm₀.trans hm_gt)])
  let z : Fin (m + 1) → s := fun k ↦
    ⟨(1 - (k.1 : ℝ) / (m : ℝ)) • x.1 + ((k.1 : ℝ) / (m : ℝ)) • y.1,
      hs x.2 y.2 (by
          have hk_le : (k.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.2
          linarith [(div_le_one hm_pos).mpr hk_le])
        (by positivity) (by ring)⟩
  have hstep (k : Fin m) : dist (z k.castSucc) (z k.succ) = dist x y / (m : ℝ) := by
    rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    have hsub : (z k.castSucc).1 - (z k.succ).1 = (m : ℝ)⁻¹ • (x.1 - y.1) := by
      simp only [z, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have h1 : (1 - (k.1 : ℝ) / (m : ℝ)) - (1 - ((k.1 : ℝ) + 1) / (m : ℝ)) = (m : ℝ)⁻¹ := by
        field_simp [hm_pos.ne']; ring
      have h2 : (k.1 : ℝ) / (m : ℝ) - ((k.1 : ℝ) + 1) / (m : ℝ) = -(m : ℝ)⁻¹ := by
        field_simp [hm_pos.ne']; ring
      calc ((1 - (k.1 : ℝ) / (m : ℝ)) • x.1 + ((k.1 : ℝ) / (m : ℝ)) • y.1) -
              ((1 - ((k.1 : ℝ) + 1) / (m : ℝ)) • x.1 + (((k.1 : ℝ) + 1) / (m : ℝ)) • y.1)
          = ((1 - (k.1 : ℝ) / (m : ℝ)) - (1 - ((k.1 : ℝ) + 1) / (m : ℝ))) • x.1 +
              ((k.1 : ℝ) / (m : ℝ) - ((k.1 : ℝ) + 1) / (m : ℝ)) • y.1 := by module
        _ = (m : ℝ)⁻¹ • (x.1 - y.1) := by rw [h1, h2]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), div_eq_inv_mul]
  refine ⟨m, z, Subtype.ext (by simp [z]), Subtype.ext (by simp [z]),
    fun k ↦ (hstep k).le.trans hm_bound, ?_⟩
  simp only [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hm_pos.ne']; linarith

/-- Positive `[Nontrivial]` witness: `Set.Icc (0 : ℝ) 1` is a length-chain space. -/
theorem isLengthChainSpace_unitInterval : IsLengthChainSpace (Set.Icc (0 : ℝ) 1) :=
  isLengthChainSpace_of_convex (convex_Icc (0 : ℝ) 1)

/-- No nontrivial discrete metric space is a length-chain space. -/
theorem not_isLengthChainSpace_of_discreteTopology {M : Type*} [MetricSpace M] [Nontrivial M]
    [DiscreteTopology M] : ¬ IsLengthChainSpace M := by
  intro h; obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({x} : Set M)) x rfl
  obtain ⟨m, z, hz0, hzm, hstep, _⟩ := h x y (ε / 2) (half_pos hε)
  have hall : ∀ k : Fin (m + 1), z k = x := fun ⟨k, hk⟩ ↦ by
    induction k with
    | zero => exact hz0
    | succ k ih =>
      have hprev : z ⟨k, by omega⟩ = x := ih (by omega)
      have hs : dist (z ⟨k, by omega⟩) (z ⟨k + 1, hk⟩) ≤ ε / 2 := hstep ⟨k, by omega⟩
      rw [hprev, dist_comm] at hs; exact hball (Metric.mem_ball.mpr (by linarith))
  exact hxy ((hall (Fin.last m)).symm.trans hzm)

/-- Negative `[Nontrivial]` witness: `ℤ` with its standard discrete metric is not a length-chain
space. -/
theorem not_isLengthChainSpace_int : ¬ IsLengthChainSpace ℤ :=
  not_isLengthChainSpace_of_discreteTopology

/-- Discrete `{0, 1}`-valued pseudometric on `Bool`. -/
@[expose, instance_reducible]
def discreteBoolMetric : PseudoMetricSpace Bool where
  dist a b := if a = b then 0 else 1
  dist_self _ := by simp
  dist_comm _ _ := by split_ifs <;> simp_all
  dist_triangle a b c := by cases a <;> cases b <;> cases c <;> norm_num

@[simp]
theorem dist_discreteBoolMetric (a b : Bool) :
    @dist Bool discreteBoolMetric.toDist a b = if a = b then 0 else 1 := rfl

/-- Negative `[Nontrivial]` witness: `Bool` with `discreteBoolMetric` is not a length-chain
space. -/
theorem not_isLengthChainSpace_bool : ¬ @IsLengthChainSpace Bool discreteBoolMetric := by
  intro h; obtain ⟨m, z, hz0, hzm, hstep, _⟩ := h false true (1 / 2) (by norm_num)
  have hall : ∀ k : Fin (m + 1), z k = false := fun ⟨k, hk⟩ ↦ by
    induction k with
    | zero => exact hz0
    | succ k ih =>
      have hprev : z ⟨k, by omega⟩ = false := ih (by omega)
      have hs := hstep ⟨k, by omega⟩
      change (if z ⟨k, by omega⟩ = z ⟨k + 1, hk⟩ then (0 : ℝ) else 1) ≤ 1 / 2 at hs
      rw [hprev] at hs; split_ifs at hs with heq <;> [exact heq.symm; linarith]
  exact Bool.false_ne_true ((hall (Fin.last m)).symm.trans hzm)

end GeometricPredicates

/-! ### 2. Maximal Separated Nets, Voronoi Partitions, and Warped Cone Graphs -/

section NetsAndVoronoi

lemma exists_maximal_separated_net {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {r : ℝ} (hr : 0 < r) :
    ∃ N : Finset M, N.Nonempty ∧
      (∀ u ∈ N, ∀ v ∈ N, u ≠ v → r ≤ dist u v) ∧ (∀ x : M, ∃ v ∈ N, dist x v < r) := by
  classical
  obtain ⟨F0, _, hF0_fin, hF0_cov⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set M)).finite_cover_balls (half_pos hr)
  let F : Finset M := hF0_fin.toFinset
  have hFcov (u : M) : ∃ c ∈ F, dist u c < r / 2 := by
    obtain ⟨c, hc, huc⟩ := Set.mem_iUnion₂.mp (hF0_cov (Set.mem_univ u))
    exact ⟨c, hF0_fin.mem_toFinset.mpr hc, huc⟩
  have hcard_le (A : Finset M) (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → r ≤ dist u v) : A.card ≤ F.card := by
    choose f hf_mem hf_dist using hFcov
    refine Finset.card_le_card_of_injOn f (fun u _ ↦ hf_mem u) fun u hu v hv heq ↦ ?_
    by_contra hne
    linarith [hA u hu v hv hne, hf_dist u, heq ▸ hf_dist v, dist_triangle_right u v (f u)]
  let S_cards : Set ℕ :=
    {n : ℕ | ∃ A : Finset M, A.card = n ∧ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → r ≤ dist u v}
  have hsingle : (1 : ℕ) ∈ S_cards := ⟨{Classical.arbitrary M}, by simp, fun u hu v hv hne ↦ by
    simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne⟩
  have hSbdd : BddAbove S_cards := ⟨F.card, by rintro _ ⟨A, rfl, hA⟩; exact hcard_le A hA⟩
  obtain ⟨N, hN_card, hN_sep⟩ := Nat.sSup_mem ⟨1, hsingle⟩ hSbdd
  have hN_ne : N.Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero (by have := hN_card ▸ le_csSup hSbdd hsingle; omega))
  refine ⟨N, hN_ne, hN_sep, fun x ↦ ?_⟩; by_contra hfar; push Not at hfar
  have hx_not : x ∉ N := fun hx ↦ by linarith [hfar x hx, dist_self x]
  have hN'_sep : ∀ u ∈ insert x N, ∀ v ∈ insert x N, u ≠ v → r ≤ dist u v := fun u hu v hv hne ↦ by
    rcases Finset.mem_insert.mp hu with hux | hu <;> rcases Finset.mem_insert.mp hv with hvx | hv
    · exact absurd (hux.trans hvx.symm) hne
    · rw [hux]; exact hfar v hv
    · rw [hvx, dist_comm]; exact hfar u hu
    · exact hN_sep u hu v hv hne
  have hle : (insert x N).card ≤ N.card := hN_card ▸ le_csSup hSbdd ⟨insert x N, rfl, hN'_sep⟩
  rw [Finset.card_insert_of_notMem hx_not] at hle; omega

section VoronoiHelpers

variable {M : Type*} [PseudoMetricSpace M]

/-- The Borel Voronoi cell of `v ∈ N` with tie-breaking along `N.equivFin`. -/
@[expose] noncomputable def voronoiCell (N : Finset M) (v : {a : M // a ∈ N}) : Set M :=
  {x : M | ∀ u : {a : M // a ∈ N}, dist x v.1 ≤ dist x u.1 ∧
    ((N.equivFin u).1 < (N.equivFin v).1 → dist x v.1 < dist x u.1)}

private lemma existsUnique_mem_voronoiCell (N : Finset M) (hN : N.Nonempty) (x : M) :
    ∃! v : {a : M // a ∈ N}, x ∈ voronoiCell N v := by
  classical
  have : Nonempty {a : M // a ∈ N} := ⟨⟨hN.choose, hN.choose_spec⟩⟩
  obtain ⟨v₀, _, hv₀⟩ :=
    Finset.univ.exists_min_image (fun u : {a : M // a ∈ N} ↦ dist x u.1) Finset.univ_nonempty
  let mins := Finset.univ.filter fun u : {a : M // a ∈ N} ↦ dist x u.1 = dist x v₀.1
  obtain ⟨v, hv_mem, hv_idx⟩ := mins.exists_min_image (fun u ↦ (N.equivFin u).1)
    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hv_d : dist x v.1 = dist x v₀.1 := (Finset.mem_filter.mp hv_mem).2
  refine ⟨v, fun u ↦ ⟨hv_d ▸ hv₀ u (Finset.mem_univ u), fun hlt ↦ ?_⟩, fun w hw ↦ ?_⟩
  · refine (hv_d ▸ hv₀ u (Finset.mem_univ u)).lt_of_ne fun heq ↦ ?_
    have := hv_idx u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hv_d⟩); omega
  · have hdw : dist x w.1 = dist x v.1 := le_antisymm (hw v).1 (hv_d ▸ hv₀ w (Finset.mem_univ w))
    refine N.equivFin.injective (Fin.ext (le_antisymm ?_ ?_))
    · by_contra hgt; linarith [(hw v).2 (lt_of_not_ge hgt)]
    · exact hv_idx w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdw.trans hv_d⟩)

/-- Canonical assignment sending `x : M` to the unique `v ∈ N` with `x ∈ voronoiCell N v`. -/
noncomputable def voronoiAssign (N : Finset M) (hN : N.Nonempty) (x : M) :
    {a : M // a ∈ N} := Classical.choose (existsUnique_mem_voronoiCell N hN x)

lemma voronoiAssign_eq_iff (N : Finset M) (hN : N.Nonempty) (x : M)
    (v : {a : M // a ∈ N}) : voronoiAssign N hN x = v ↔ x ∈ voronoiCell N v :=
  let h := Classical.choose_spec (existsUnique_mem_voronoiCell N hN x)
  ⟨fun heq ↦ heq ▸ h.1, fun hv ↦ (h.2 v hv).symm⟩

lemma measurableSet_voronoiCell [MeasurableSpace M] [BorelSpace M] (N : Finset M)
    (v : {a : M // a ∈ N}) : MeasurableSet (voronoiCell N v) := by
  have heq : voronoiCell N v =
      (⋂ u : {a : M // a ∈ N}, {x : M | dist x v.1 ≤ dist x u.1}) ∩
        (⋂ u ∈ {u : {a : M // a ∈ N} | (N.equivFin u).1 < (N.equivFin v).1},
          {x : M | dist x v.1 < dist x u.1}) := by
    ext x; simp only [voronoiCell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h ↦ ⟨fun u ↦ (h u).1, fun u hu ↦ (h u).2 hu⟩, fun ⟨h1, h2⟩ u ↦ ⟨h1 u, h2 u⟩⟩
  rw [heq]
  exact (MeasurableSet.iInter fun _ ↦ (isClosed_le (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const)).measurableSet).inter
    (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      (isOpen_lt (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).measurableSet)

private lemma ball_subset_voronoiCell {N : Finset M} {r : ℝ}
    (hsep : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → r ≤ dist u v) (v : {a : M // a ∈ N}) :
    Metric.ball v.1 (r / 2) ⊆ voronoiCell N v := fun x hx u ↦ by
  by_cases huv : u = v
  · subst huv; exact ⟨le_rfl, fun hlt ↦ absurd hlt (lt_irrefl _)⟩
  · have htri := dist_triangle v.1 x u.1; rw [dist_comm v.1 x] at htri
    have hlt : dist x v.1 < dist x u.1 := by
      linarith [Metric.mem_ball.mp hx, hsep v.1 v.2 u.1 u.2 (fun h ↦ huv (Subtype.ext h.symm))]
    exact ⟨hlt.le, fun _ ↦ hlt⟩

lemma voronoiCell_subset_ball {N : Finset M} {r : ℝ}
    (hcov : ∀ x : M, ∃ v ∈ N, dist x v < r) (v : {a : M // a ∈ N}) :
    voronoiCell N v ⊆ Metric.ball v.1 r := fun x hx ↦ by
  obtain ⟨u, hu, hxu⟩ := hcov x; rw [Metric.mem_ball]; linarith [(hx ⟨u, hu⟩).1]

lemma voronoiCell_pairwiseDisjoint (N : Finset M) (hN : N.Nonempty)
    (F : Finset {a : M // a ∈ N}) :
    Set.PairwiseDisjoint (F : Set {a : M // a ∈ N}) (fun v ↦ voronoiCell N v) :=
  fun _ _ _ _ huv ↦ Set.disjoint_left.mpr fun x hxu hxv ↦ huv <|
    ((voronoiAssign_eq_iff N hN x _).mpr hxu).symm.trans ((voronoiAssign_eq_iff N hN x _).mpr hxv)

lemma sum_voronoiCell_measure_eq_one [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    [IsProbabilityMeasure μ] (N : Finset M) (hN : N.Nonempty) :
    ∑ v : {a : M // a ∈ N}, (μ (voronoiCell N v)).toReal = 1 := by
  have hsum : ∑ v : {a : M // a ∈ N}, μ (voronoiCell N v) = 1 := by
    rw [← measure_biUnion_finset (voronoiCell_pairwiseDisjoint N hN Finset.univ)
      (fun v _ ↦ measurableSet_voronoiCell N v)]
    convert measure_univ (μ := μ); ext x
    simp only [Finset.mem_univ, Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨voronoiAssign N hN x, trivial, (voronoiAssign_eq_iff N hN x _).mp rfl⟩
  rw [← ENNReal.toReal_sum (fun v _ ↦ measure_ne_top μ _), hsum, ENNReal.toReal_one]

lemma voronoi_ahlfors_bounds [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {α c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hball : ∀ (x : M) (r : ℝ), 0 < r → r ≤ Metric.diam (Set.univ : Set M) →
      μ (Metric.ball x r) ≠ ⊤ ∧ c₁ * r ^ α ≤ (μ (Metric.ball x r)).toReal ∧
        (μ (Metric.ball x r)).toReal ≤ c₂ * r ^ α)
    {N : Finset M} (hN : N.Nonempty) {r : ℝ} (hr : 0 < r)
    (hrD : r ≤ Metric.diam (Set.univ : Set M))
    (hsep : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → r ≤ dist u v)
    (hcov : ∀ x : M, ∃ v ∈ N, dist x v < r) :
    let a₁ : ℝ := c₁ * (1 / 2 : ℝ) ^ α
    (∀ v : {a : M // a ∈ N}, a₁ * r ^ α ≤ (μ (voronoiCell N v)).toReal ∧
      (μ (voronoiCell N v)).toReal ≤ c₂ * r ^ α) ∧
    (1 / (c₂ * r ^ α) ≤ (N.card : ℝ) ∧ (N.card : ℝ) ≤ 1 / (a₁ * r ^ α)) ∧
    (∀ v : {a : M // a ∈ N}, (a₁ / c₂) * (N.card : ℝ)⁻¹ ≤ (μ (voronoiCell N v)).toReal ∧
      (μ (voronoiCell N v)).toReal ≤ (c₂ / a₁) * (N.card : ℝ)⁻¹) := by
  intro a₁; have ha₁_pos : 0 < a₁ := mul_pos hc₁ (Real.rpow_pos_of_pos (by norm_num) α)
  have hrα_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hcell (v : {a : M // a ∈ N}) :
      a₁ * r ^ α ≤ (μ (voronoiCell N v)).toReal ∧ (μ (voronoiCell N v)).toReal ≤ c₂ * r ^ α := by
    have hmul : (r / 2) ^ α = (1 / 2 : ℝ) ^ α * r ^ α := by
      rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity), mul_comm, one_div]
    refine ⟨?_, (ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono (voronoiCell_subset_ball hcov v))).trans (hball v.1 r hr hrD).2.2⟩
    calc a₁ * r ^ α = c₁ * (r / 2) ^ α := by rw [hmul]; simp only [a₁]; ring
      _ ≤ (μ (Metric.ball v.1 (r / 2))).toReal :=
          (hball v.1 (r / 2) (half_pos hr) (by linarith)).2.1
      _ ≤ _ := ENNReal.toReal_mono (measure_ne_top μ _)
          (measure_mono (ball_subset_voronoiCell hsep v))
  have hsum1 := sum_voronoiCell_measure_eq_one μ N hN
  have hcard_eq : (Fintype.card {a : M // a ∈ N} : ℝ) = (N.card : ℝ) := by simp [Fintype.card_coe]
  have hsum_low : (N.card : ℝ) * (a₁ * r ^ α) ≤ 1 := by
    rw [← hsum1, ← hcard_eq, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v _ ↦ (hcell v).1
  have hsum_high : 1 ≤ (N.card : ℝ) * (c₂ * r ^ α) := by
    rw [← hsum1, ← hcard_eq, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v _ ↦ (hcell v).2
  have hN_pos : (0 : ℝ) < (N.card : ℝ) := Nat.cast_pos.mpr hN.card_pos
  refine ⟨hcell, ⟨(div_le_iff₀ (mul_pos hc₂ hrα_pos)).mpr (by linarith),
    (le_div_iff₀ (mul_pos ha₁_pos hrα_pos)).mpr (by linarith)⟩, fun v ↦ ⟨?_, ?_⟩⟩
  · have hrα_ge : (c₂ * (N.card : ℝ))⁻¹ ≤ r ^ α :=
      (inv_le_iff_one_le_mul₀ (mul_pos hc₂ hN_pos)).mpr (by linarith)
    calc (a₁ / c₂) * (N.card : ℝ)⁻¹ = a₁ * (c₂ * (N.card : ℝ))⁻¹ := by
          rw [mul_inv, div_eq_mul_inv]; ring
      _ ≤ a₁ * r ^ α := mul_le_mul_of_nonneg_left hrα_ge ha₁_pos.le
      _ ≤ _ := (hcell v).1
  · have hrα_le : r ^ α ≤ 1 / (a₁ * (N.card : ℝ)) :=
      (le_div_iff₀ (mul_pos ha₁_pos hN_pos)).mpr (by linarith)
    calc (μ (voronoiCell N v)).toReal ≤ c₂ * r ^ α := (hcell v).2
      _ ≤ c₂ * (1 / (a₁ * (N.card : ℝ))) := mul_le_mul_of_nonneg_left hrα_le hc₂.le
      _ = (c₂ / a₁) * (N.card : ℝ)⁻¹ := by ring

end VoronoiHelpers

private lemma voronoiAssign_self {M : Type*} [MetricSpace M] (N : Finset M) (hN : N.Nonempty)
    (v : {a : M // a ∈ N}) : voronoiAssign N hN v.1 = v :=
  (voronoiAssign_eq_iff N hN v.1 v).mpr fun _ ↦ by
    rw [dist_self]
    exact ⟨dist_nonneg, fun h ↦ dist_pos.mpr fun e ↦ lt_irrefl _ (Subtype.ext e ▸ h)⟩

private noncomputable def chainCost {M : Type*} (c : M → M → ℝ) : M → List M → ℝ
  | _, [] => 0 | x, y :: l => c x y + chainCost c y l

private def chainAll {M : Type*} (P : M → M → Prop) : M → List M → Prop
  | _, [] => True | x, y :: l => P x y ∧ chainAll P y l

private lemma list_getLastD_append {α : Type*} :
    ∀ (x : α) (l₁ l₂ : List α), (l₁ ++ l₂).getLastD x = l₂.getLastD (l₁.getLastD x)
  | _, [], _ => rfl
  | _, y :: l₁, l₂ => by
    simpa only [List.cons_append, List.getLastD_cons] using list_getLastD_append y l₁ l₂

private lemma chainCost_append {M : Type*} (c : M → M → ℝ) :
    ∀ (x : M) (l₁ l₂ : List M),
      chainCost c x (l₁ ++ l₂) = chainCost c x l₁ + chainCost c (l₁.getLastD x) l₂
  | _, [], _ => by simp [chainCost]
  | _, y :: l₁, l₂ => by
    simp only [List.cons_append, chainCost, List.getLastD_cons, chainCost_append c y l₁ l₂]
    ring

private lemma chainAll_append {M : Type*} {P : M → M → Prop} :
    ∀ {x : M} {l₁ l₂ : List M},
      chainAll P x l₁ → chainAll P (l₁.getLastD x) l₂ → chainAll P x (l₁ ++ l₂)
  | _, [], _, _, h2 => h2
  | _, _ :: _, _, ⟨hxy, h1⟩, h2 =>
    ⟨hxy, chainAll_append h1 (by simpa only [List.getLastD_cons] using h2)⟩

private lemma finChain_to_list {M : Type*} (c : M → M → ℝ) :
    ∀ (n : ℕ) (p : Fin (n + 1) → M),
      ∃ l : List M, l.getLastD (p 0) = p (Fin.last n) ∧
        chainCost c (p 0) l = ∑ k : Fin n, c (p k.castSucc) (p k.succ)
  | 0, _ => ⟨[], rfl, by simp [chainCost]⟩
  | n + 1, p => by
    obtain ⟨l, hlast, hcost⟩ := finChain_to_list c n (fun k : Fin (n + 1) ↦ p k.succ)
    refine ⟨p (Fin.succ 0) :: l, by rw [List.getLastD_cons, hlast]; rfl, ?_⟩
    rw [chainCost, hcost, Fin.sum_univ_succ]; rfl

section WarpedConeGraphHelpers

variable {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]

/-- The undirected graph on a finite net `N ⊆ M` joining distinct vertices at warped-cone
distance at most `4`. -/
@[expose] def warpedConeGraph {S : Finset Γ} (hS : ∀ s ∈ S, s⁻¹ ∈ S) {t : ℝ} (ht : 0 ≤ t)
    (N : Finset M) : SimpleGraph {a : M // a ∈ N} where
  Adj u v := u ≠ v ∧ warpedConeDist S t u.1 v.1 ≤ 4
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [warpedConeDist_symm hS ht]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

theorem warpedConeGraph_def {S : Finset Γ} (hS : ∀ s ∈ S, s⁻¹ ∈ S) {t : ℝ} (ht : 0 ≤ t)
    (N : Finset M) :
    warpedConeGraph hS ht N =
      { Adj := fun u v ↦ u ≠ v ∧ warpedConeDist S t u.1 v.1 ≤ 4
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [warpedConeDist_symm hS ht]⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ } := by rfl

@[simp, grind =]
theorem warpedConeGraph_adj {S : Finset Γ} (hS : ∀ s ∈ S, s⁻¹ ∈ S) {t : ℝ} (ht : 0 ≤ t)
    (N : Finset M) (u v : {a : M // a ∈ N}) :
    (warpedConeGraph hS ht N).Adj u v ↔ u ≠ v ∧ warpedConeDist S t u.1 v.1 ≤ 4 := by rfl

private lemma warpedConeChain_pulling {S : Finset Γ} {K t : ℝ} (hK : 1 ≤ K) (ht : 0 < t)
    (hLip : ∀ s ∈ S, ∀ x y : M, dist (s • x) (s • y) ≤ K * dist x y) :
    ∀ (n : ℕ) (p : Fin (n + 1) → M),
      ∃ l : List Γ, (∀ s ∈ l, s ∈ S) ∧
        (l.length : ℝ) + (t / K ^ l.length) * dist (l.prod • p 0) (p (Fin.last n)) ≤
          ∑ k : Fin n, warpedConeStepCost S t (p k.castSucc) (p k.succ)
  | 0, _ => ⟨[], by simp, by simp⟩
  | n + 1, p => by
    classical
    obtain ⟨l, hl_mem, hl_bound⟩ :=
      warpedConeChain_pulling hK ht hLip n (fun k : Fin (n + 1) ↦ p k.castSucc)
    have hK_pos : 0 < K := zero_lt_one.trans_le hK
    have hKl_ge1 : 1 ≤ K ^ l.length := one_le_pow₀ hK
    have hKl_pos : 0 < K ^ l.length := zero_lt_one.trans_le hKl_ge1
    have hsum_eq :
        ∑ k : Fin (n + 1), warpedConeStepCost S t (p k.castSucc) (p k.succ) =
          (∑ k : Fin n, warpedConeStepCost S t (p k.castSucc.castSucc) (p k.succ.castSucc)) +
            warpedConeStepCost S t (p (Fin.last n).castSucc) (p (Fin.last (n + 1))) := by
      rw [Fin.sum_univ_castSucc]
      exact congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ by
        rw [show (k.succ : Fin (n + 1)).castSucc = k.castSucc.succ from Fin.ext rfl])
    set a := p (Fin.last n).castSucc; set b := p (Fin.last (n + 1))
    set step := warpedConeStepCost S t a b
    have hstep_def : step = if ∃ s ∈ S, s • a = b then min (t * dist a b) 1 else t * dist a b :=
      warpedConeStepCost_def S t a b
    have h0eq : p (0 : Fin (n + 1)).castSucc = p 0 := rfl; rw [h0eq] at hl_bound
    by_cases hcont : step = t * dist a b
    · refine ⟨l, hl_mem, ?_⟩
      have hmul_tri : (t / K ^ l.length) * dist (l.prod • p 0) b ≤
          (t / K ^ l.length) * dist (l.prod • p 0) a + t * dist a b := by
        have h1 := mul_le_mul_of_nonneg_left (dist_triangle (l.prod • p 0) a b)
          (show 0 ≤ t / K ^ l.length by positivity)
        have h2 := mul_le_mul_of_nonneg_right (div_le_self ht.le hKl_ge1)
          (dist_nonneg (x := a) (y := b))
        linarith
      rw [hsum_eq]; change (l.length : ℝ) + (t / K ^ l.length) * dist (l.prod • p 0) b ≤ _
      linarith
    · have hex : ∃ s ∈ S, s • a = b := by
        by_contra hno; simp only [hno, ↓reduceIte] at hstep_def; exact hcont hstep_def
      obtain ⟨s, hs, hsab⟩ := hex
      have hstep_one : step = 1 := by
        simp only [show ∃ r ∈ S, r • a = b from ⟨s, hs, hsab⟩, ↓reduceIte] at hstep_def
        rcases min_cases (t * dist a b) 1 with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact absurd (hstep_def.trans hm) hcont
        · exact hstep_def.trans hm
      refine ⟨s :: l, fun r hr ↦ (List.mem_cons.mp hr).elim (· ▸ hs) (hl_mem r), ?_⟩
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.prod_cons, mul_smul]
      have hscaled : (t / K ^ (l.length + 1)) * dist (s • (l.prod • p 0)) b ≤
          (t / K ^ l.length) * dist (l.prod • p 0) a :=
        (mul_le_mul_of_nonneg_left (hsab ▸ hLip s hs (l.prod • p 0) a) (by positivity)).trans_eq
          (by rw [pow_succ]; field_simp [hK_pos.ne', hKl_pos.ne'])
      rw [hsum_eq]
      change (l.length : ℝ) + 1 +
        (t / K ^ (l.length + 1)) * dist (s • (l.prod • p 0)) b ≤ _
      linarith

private noncomputable def wordBall (S : Finset Γ) : ℕ → Finset Γ
  | 0 => {1}
  | k + 1 => by classical exact wordBall S k ∪ S.biUnion fun s ↦ (wordBall S k).image (s * ·)

private lemma card_wordBall_le (S : Finset Γ) : ∀ k : ℕ, (wordBall S k).card ≤ (S.card + 1) ^ k
  | 0 => by simp [wordBall]
  | k + 1 => by
    classical
    calc (wordBall S (k + 1)).card
        ≤ (wordBall S k).card + ∑ s ∈ S, ((wordBall S k).image (s * ·)).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
      _ ≤ (wordBall S k).card + ∑ _s ∈ S, (wordBall S k).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le) _
      _ = (S.card + 1) * (wordBall S k).card := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ (S.card + 1) ^ (k + 1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_left _ (card_wordBall_le S k)

private lemma list_prod_mem_wordBall (S : Finset Γ) :
    ∀ (k : ℕ) (l : List Γ), l.length ≤ k → (∀ s ∈ l, s ∈ S) → l.prod ∈ wordBall S k
  | 0, [], _, _ => by simp [wordBall]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | k + 1, [], _, _ => by
    classical
    exact Finset.mem_union_left _ (list_prod_mem_wordBall S k [] (Nat.zero_le k) (by simp))
  | k + 1, s :: l, hlen, hmem => by
    classical
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hmem s List.mem_cons_self,
      Finset.mem_image.mpr ⟨l.prod, list_prod_mem_wordBall S k l (Nat.le_of_succ_le_succ hlen)
        (fun r hr ↦ hmem r (List.mem_cons_of_mem s hr)), rfl⟩⟩)

private lemma card_net_in_ball_le [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {α c₁ c₂ : ℝ} (hα : 0 < α) (hD : 0 < Metric.diam (Set.univ : Set M))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hball : ∀ (x : M) (r : ℝ), 0 < r → r ≤ Metric.diam (Set.univ : Set M) →
      μ (Metric.ball x r) ≠ ⊤ ∧ c₁ * r ^ α ≤ (μ (Metric.ball x r)).toReal ∧
        (μ (Metric.ball x r)).toReal ≤ c₂ * r ^ α)
    {N : Finset M} (hN : N.Nonempty) {r : ℝ} (hr : 0 < r)
    (hrD : r ≤ Metric.diam (Set.univ : Set M))
    (hsep : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → r ≤ dist u v)
    (hcov : ∀ x : M, ∃ v ∈ N, dist x v < r) {R : ℝ} (hR : 1 ≤ R) (z : M) :
    (Finset.univ.filter fun v : {a : M // a ∈ N} ↦ dist z v.1 < R * r).card ≤
      Nat.ceil (max c₂ (1 / Metric.diam (Set.univ : Set M) ^ α) * (R + 1) ^ α /
        (c₁ * (1 / 2 : ℝ) ^ α)) := by
  classical
  set a₁ : ℝ := c₁ * (1 / 2 : ℝ) ^ α
  set Cvol : ℝ := max c₂ (1 / Metric.diam (Set.univ : Set M) ^ α)
  have ha₁_pos : 0 < a₁ := mul_pos hc₁ (Real.rpow_pos_of_pos (by norm_num) α)
  have hrα_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hcell := (voronoi_ahlfors_bounds hc₁ hc₂ hball hN hr hrD hsep hcov).1
  let F : Finset {a : M // a ∈ N} := Finset.univ.filter fun v ↦ dist z v.1 < R * r
  have hsub : (⋃ v ∈ F, voronoiCell N v) ⊆ Metric.ball z ((R + 1) * r) := fun x hx ↦ by
    obtain ⟨v, hzv, hxv⟩ := Set.mem_iUnion₂.mp hx
    have hzv' : dist z v.1 < R * r := (Finset.mem_filter.mp hzv).2
    rw [Metric.mem_ball, dist_comm]
    have htri := dist_triangle z v.1 x; rw [dist_comm v.1 x] at htri
    nlinarith [Metric.mem_ball.mp (voronoiCell_subset_ball hcov v hxv)]
  have hball_vol : (μ (Metric.ball z ((R + 1) * r))).toReal ≤ Cvol * (R + 1) ^ α * r ^ α := by
    have hR1 : 0 < R + 1 := by linarith
    have hmul : ((R + 1) * r) ^ α = (R + 1) ^ α * r ^ α := Real.mul_rpow hR1.le hr.le
    by_cases hle : (R + 1) * r ≤ Metric.diam (Set.univ : Set M)
    · calc (μ (Metric.ball z ((R + 1) * r))).toReal
          ≤ c₂ * ((R + 1) * r) ^ α := (hball z ((R + 1) * r) (mul_pos hR1 hr) hle).2.2
        _ ≤ Cvol * ((R + 1) * r) ^ α :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (mul_pos hR1 hr).le α)
        _ = Cvol * (R + 1) ^ α * r ^ α := by rw [hmul]; ring
    · have hDα_pos : 0 < Metric.diam (Set.univ : Set M) ^ α := Real.rpow_pos_of_pos hD α
      have h1 : (μ (Metric.ball z ((R + 1) * r))).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top
          (by rw [← measure_univ (μ := μ)]; exact measure_mono (Set.subset_univ _))).trans_eq
          ENNReal.toReal_one
      calc (μ (Metric.ball z ((R + 1) * r))).toReal ≤ 1 := h1
        _ = (1 / Metric.diam (Set.univ : Set M) ^ α) * Metric.diam (Set.univ : Set M) ^ α := by
            field_simp [hDα_pos.ne']
        _ ≤ Cvol * ((R + 1) * r) ^ α := mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow hD.le (lt_of_not_ge hle).le hα.le) hDα_pos.le
            (le_trans (by positivity) (le_max_right c₂ _))
        _ = Cvol * (R + 1) ^ α * r ^ α := by rw [hmul]; ring
  have hsum_le : (F.card : ℝ) * (a₁ * r ^ α) ≤ (μ (Metric.ball z ((R + 1) * r))).toReal := by
    calc (F.card : ℝ) * (a₁ * r ^ α)
        = ∑ _v ∈ F, (a₁ * r ^ α) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ F, (μ (voronoiCell N v)).toReal := Finset.sum_le_sum fun v _ ↦ (hcell v).1
      _ = (μ (⋃ v ∈ F, voronoiCell N v)).toReal := by
          rw [← ENNReal.toReal_sum (fun v _ ↦ measure_ne_top μ _),
            measure_biUnion_finset (voronoiCell_pairwiseDisjoint N hN F)
              (fun v _ ↦ measurableSet_voronoiCell N v)]
      _ ≤ _ := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
  have hcard_real : (F.card : ℝ) ≤ Cvol * (R + 1) ^ α / a₁ := (le_div_iff₀ ha₁_pos).mpr
    (le_of_mul_le_mul_right (by linarith [hsum_le.trans hball_vol]) hrα_pos)
  exact_mod_cast hcard_real.trans (Nat.le_ceil _)

lemma degree_warpedConeGraph_le [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {S : Finset Γ} (hS : ∀ s ∈ S, s⁻¹ ∈ S) {K : ℝ} (hK : 1 ≤ K)
    (hLip : ∀ s ∈ S, ∀ x y : M, dist (s • x) (s • y) ≤ K * dist x y)
    {α c₁ c₂ : ℝ} (hα : 0 < α) (hD : 0 < Metric.diam (Set.univ : Set M))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hball : ∀ (x : M) (r : ℝ), 0 < r → r ≤ Metric.diam (Set.univ : Set M) →
      μ (Metric.ball x r) ≠ ⊤ ∧ c₁ * r ^ α ≤ (μ (Metric.ball x r)).toReal ∧
        (μ (Metric.ball x r)).toReal ≤ c₂ * r ^ α)
    {t : ℝ} (ht : 0 < t) {N : Finset M} (hN : N.Nonempty)
    (hsep : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → min (1 / t) (Metric.diam (Set.univ : Set M) / 2) ≤ dist u v)
    (hcov : ∀ x : M, ∃ v ∈ N, dist x v < min (1 / t) (Metric.diam (Set.univ : Set M) / 2))
    [DecidableRel (warpedConeGraph hS ht.le N).Adj] (u : {a : M // a ∈ N}) :
    (warpedConeGraph hS ht.le N).degree u ≤
      max ((S.card + 1) ^ 4 * Nat.ceil (max c₂ (1 / Metric.diam (Set.univ : Set M) ^ α) *
            (5 * K ^ 4 + 1) ^ α / (c₁ * (1 / 2 : ℝ) ^ α)))
        (Nat.ceil (1 / (c₁ * (1 / 2 : ℝ) ^ α * (Metric.diam (Set.univ : Set M) / 2) ^ α))) := by
  classical
  set D_M := Metric.diam (Set.univ : Set M); set r := min (1 / t) (D_M / 2)
  have hr_pos : 0 < r := lt_min (one_div_pos.mpr ht) (half_pos hD)
  have hrD : r ≤ D_M := (min_le_right _ _).trans (by linarith)
  by_cases ht_small : D_M / 2 ≤ 1 / t
  · have hcard_le := (voronoi_ahlfors_bounds hc₁ hc₂ hball hN hr_pos hrD hsep hcov).2.1.2
    rw [show r = D_M / 2 from min_eq_right ht_small] at hcard_le
    have hdeg_le : (warpedConeGraph hS ht.le N).degree u ≤ N.card :=
      (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_coe])
    have hnat : N.card ≤ Nat.ceil (1 / (c₁ * (1 / 2 : ℝ) ^ α * (D_M / 2) ^ α)) := by
      exact_mod_cast hcard_le.trans (Nat.le_ceil _)
    exact (hdeg_le.trans hnat).trans (le_max_right _ _)
  · have hr_eq : r = 1 / t := min_eq_left (le_of_not_ge ht_small)
    have hsub : (warpedConeGraph hS ht.le N).neighborFinset u ⊆
        (wordBall S 4).biUnion fun g ↦
          Finset.univ.filter fun v : {a : M // a ∈ N} ↦ dist (g • u.1) v.1 < 5 * K ^ 4 * r := by
      intro v hv
      have hdist_lt : warpedConeDist S t u.1 v.1 < 5 :=
        lt_of_le_of_lt ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).2 (by norm_num)
      rw [warpedConeDist_def] at hdist_lt
      have hne : {c : ℝ | ∃ (n : ℕ) (p : Fin (n + 1) → M), p 0 = u.1 ∧ p (Fin.last n) = v.1 ∧
          c = ∑ k : Fin n, warpedConeStepCost S t (p k.castSucc) (p k.succ)}.Nonempty :=
        ⟨warpedConeStepCost S t u.1 v.1, 1, ![u.1, v.1], rfl, rfl, by simp⟩
      obtain ⟨_, ⟨n, p, hp0, hpn, rfl⟩, hc_lt⟩ := exists_lt_of_csInf_lt hne hdist_lt
      obtain ⟨l, hl_mem, hl_bound⟩ := warpedConeChain_pulling hK ht hLip n p
      rw [hp0, hpn] at hl_bound; have hK_pos : 0 < K := zero_lt_one.trans_le hK
      have hlen_le : l.length ≤ 4 := by
        have h1 : (l.length : ℝ) < 5 := by
          linarith [show (0 : ℝ) ≤ (t / K ^ l.length) * dist (l.prod • u.1) v.1 by positivity]
        have : l.length < 5 := by exact_mod_cast h1
        omega
      have hdist_pull : dist (l.prod • u.1) v.1 < 5 * K ^ 4 * r := by
        have h1 : (t / K ^ l.length) * dist (l.prod • u.1) v.1 < 5 := by
          linarith [Nat.cast_nonneg (α := ℝ) l.length]
        have h2 : dist (l.prod • u.1) v.1 < 5 * K ^ l.length / t := by
          rw [lt_div_iff₀ ht]; linarith [(div_lt_iff₀ (pow_pos hK_pos l.length)).mp
            ((div_mul_eq_mul_div t (K ^ l.length) (dist (l.prod • u.1) v.1)) ▸ h1)]
        calc dist (l.prod • u.1) v.1 < 5 * K ^ l.length / t := h2
          _ ≤ 5 * K ^ 4 / t := by gcongr
          _ = 5 * K ^ 4 * r := by rw [hr_eq]; ring
      exact Finset.mem_biUnion.mpr ⟨l.prod, list_prod_mem_wordBall S 4 l hlen_le hl_mem,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist_pull⟩⟩
    have hR : 1 ≤ 5 * K ^ 4 := by linarith [one_le_pow₀ hK (n := 4)]
    refine le_trans ?_ (le_max_left _ _)
    calc (warpedConeGraph hS ht.le N).degree u
        ≤ ∑ g ∈ wordBall S 4, (Finset.univ.filter fun v : {a : M // a ∈ N} ↦
            dist (g • u.1) v.1 < 5 * K ^ 4 * r).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ wordBall S 4, _ := Finset.sum_le_sum fun g _ ↦
          card_net_in_ball_le hα hD hc₁ hc₂ hball hN hr_pos hrD hsep hcov hR (g • u.1)
      _ = (wordBall S 4).card * _ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_wordBall_le S 4)

private lemma refine_warpedConeStep_list (S : Finset Γ) {t : ℝ} (ht : 0 < t)
    (hLen : IsLengthChainSpace M) (a b : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List M, l.getLastD a = b ∧
      chainAll (fun u v ↦ warpedConeStepCost S t u v ≤ 1) a l ∧
      chainCost (warpedConeStepCost S t) a l ≤ warpedConeStepCost S t a b + ε := by
  classical
  by_cases hle1 : warpedConeStepCost S t a b ≤ 1
  · exact ⟨[b], rfl, ⟨hle1, trivial⟩, by simp [chainCost, hε.le]⟩
  · have hcost_eq : warpedConeStepCost S t a b = t * dist a b := by
      rw [warpedConeStepCost_def] at hle1 ⊢; split_ifs at hle1 ⊢ <;>
        [exact absurd (min_le_right _ _) hle1; rfl]
    set δ : ℝ := min (1 / t) (ε / t)
    obtain ⟨m, z, hz0, hzm, hstep, htot⟩ := hLen a b δ (lt_min (one_div_pos.mpr ht) (div_pos hε ht))
    have hsc (u v : M) : warpedConeStepCost S t u v ≤ t * dist u v := by
      rw [warpedConeStepCost_def]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    have haux : ∀ (k : ℕ) (w : Fin (k + 1) → M),
        (∀ j : Fin k, dist (w j.castSucc) (w j.succ) ≤ δ) →
        ∃ l : List M, l.getLastD (w 0) = w (Fin.last k) ∧
          chainAll (fun u v ↦ warpedConeStepCost S t u v ≤ 1) (w 0) l ∧
          chainCost (warpedConeStepCost S t) (w 0) l ≤
            t * ∑ j : Fin k, dist (w j.castSucc) (w j.succ) := by
      intro k; induction k with
      | zero => intro _ _; exact ⟨[], rfl, trivial, by simp [chainCost]⟩
      | succ k ih =>
        intro w hw
        obtain ⟨l, hl_last, hl_all, hl_cost⟩ :=
          ih (fun j : Fin (k + 1) ↦ w j.succ) (fun j ↦ hw j.succ)
        have hstep0 : warpedConeStepCost S t (w 0) (w (Fin.succ 0)) ≤ 1 := (hsc _ _).trans
          ((mul_le_mul_of_nonneg_left ((hw 0).trans (min_le_left _ _)) ht.le).trans_eq
            (mul_one_div_cancel ht.ne'))
        refine ⟨w (Fin.succ 0) :: l, by rw [List.getLastD_cons, hl_last]; rfl, ⟨hstep0, hl_all⟩, ?_⟩
        rw [chainCost, Fin.sum_univ_succ, mul_add]
        exact add_le_add (hsc (w 0) (w (Fin.succ 0))) hl_cost
    obtain ⟨l, hl_last, hl_all, hl_cost⟩ := haux m z hstep
    rw [hz0] at hl_last hl_all hl_cost; rw [hzm] at hl_last
    refine ⟨l, hl_last, hl_all, hl_cost.trans ?_⟩
    have hδ_le : dist a b + δ ≤ dist a b + ε / t := add_le_add_right (min_le_right _ _) _
    calc t * ∑ j : Fin m, dist (z j.castSucc) (z j.succ)
        ≤ t * (dist a b + δ) := mul_le_mul_of_nonneg_left htot ht.le
      _ ≤ t * (dist a b + ε / t) := mul_le_mul_of_nonneg_left hδ_le ht.le
      _ = warpedConeStepCost S t a b + ε := by rw [mul_add, mul_div_cancel₀ ε ht.ne', hcost_eq]

private lemma refine_warpedConeList (S : Finset Γ) {t : ℝ} (ht : 0 < t)
    (hLen : IsLengthChainSpace M) :
    ∀ (x : M) (l : List M) {ε : ℝ}, 0 < ε →
      ∃ q : List M, q.getLastD x = l.getLastD x ∧
        chainAll (fun u v ↦ warpedConeStepCost S t u v ≤ 1) x q ∧
        chainCost (warpedConeStepCost S t) x q ≤ chainCost (warpedConeStepCost S t) x l + ε
  | _, [], _, hε => ⟨[], rfl, trivial, by simp [chainCost, hε.le]⟩
  | x, y :: l, _, hε => by
    obtain ⟨q₁, hq₁_last, hq₁_all, hq₁_cost⟩ :=
      refine_warpedConeStep_list S ht hLen x y (half_pos hε)
    obtain ⟨q₂, hq₂_last, hq₂_all, hq₂_cost⟩ := refine_warpedConeList S ht hLen y l (half_pos hε)
    refine ⟨q₁ ++ q₂, by rw [list_getLastD_append, hq₁_last, hq₂_last, List.getLastD_cons],
      chainAll_append hq₁_all (hq₁_last.symm ▸ hq₂_all), ?_⟩
    rw [chainCost_append, hq₁_last, chainCost]; linarith

private lemma warpedConeDist_le_stepCost (S : Finset Γ) {t : ℝ} (ht : 0 ≤ t) (a b : M) :
    warpedConeDist S t a b ≤ warpedConeStepCost S t a b := by
  rw [warpedConeDist_def]
  refine csInf_le ⟨0, by
    rintro _ ⟨_, _, -, -, rfl⟩; refine Finset.sum_nonneg fun _ _ ↦ ?_
    classical rw [warpedConeStepCost_def]; split_ifs <;>
      [exact le_min (mul_nonneg ht dist_nonneg) zero_le_one; exact mul_nonneg ht dist_nonneg]⟩
    ⟨1, ![a, b], rfl, rfl, by simp⟩

private lemma graphDist_le_of_unit_step_list {S : Finset Γ} (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    {t : ℝ} (ht : 0 ≤ t) {N : Finset M} (f : M → {a : M // a ∈ N})
    (hf : ∀ x : M, warpedConeDist S t x (f x).1 ≤ 1) :
    ∀ (l : List M) (a x : M) (acc : ℝ), 0 ≤ acc → acc ≤ 2 → warpedConeDist S t a x ≤ acc →
      chainAll (fun u v ↦ warpedConeStepCost S t u v ≤ 1) x l →
      (warpedConeGraph hS ht N).Reachable (f a) (f (l.getLastD x)) ∧
        ((warpedConeGraph hS ht N).dist (f a) (f (l.getLastD x)) : ℝ) ≤
          acc + chainCost (warpedConeStepCost S t) x l + 1 := by
  have hstep_le1 (u v : M) (huv : warpedConeDist S t u v ≤ 2) :
      (warpedConeGraph hS ht N).Reachable (f u) (f v) ∧
        ((warpedConeGraph hS ht N).dist (f u) (f v) : ℝ) ≤ 1 := by
    have htri : warpedConeDist S t (f u).1 (f v).1 ≤ 4 := by
      have hfu : warpedConeDist S t (f u).1 u ≤ 1 := by rw [warpedConeDist_symm hS ht]; exact hf u
      linarith [warpedConeDist_triangle S ht (f u).1 u (f v).1,
        warpedConeDist_triangle S ht u v (f v).1, hf v]
    by_cases heq : f u = f v
    · rw [heq]; exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
    · have hadj : (warpedConeGraph hS ht N).Adj (f u) (f v) := ⟨heq, htri⟩
      have hle : (warpedConeGraph hS ht N).dist (f u) (f v) ≤ 1 :=
        (warpedConeGraph hS ht N).dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      exact ⟨hadj.reachable, by exact_mod_cast hle⟩
  intro l; induction l with
  | nil =>
    intro a x acc hacc0 hacc2 hax _; obtain ⟨hr, hd⟩ := hstep_le1 a x (hax.trans hacc2)
    simp only [List.getLastD_nil, chainCost, add_zero]; exact ⟨hr, by linarith⟩
  | cons y l ih =>
    intro a x acc hacc0 hacc2 hax ⟨hxy1, hl_all⟩; set s := warpedConeStepCost S t x y
    have hs_nn : 0 ≤ s := by
      classical rw [show s = warpedConeStepCost S t x y from rfl, warpedConeStepCost_def]
      split_ifs
      · exact le_min (mul_nonneg ht dist_nonneg) zero_le_one
      · exact mul_nonneg ht dist_nonneg
    have hxy_d : warpedConeDist S t x y ≤ s := warpedConeDist_le_stepCost S ht x y
    by_cases hle2 : acc + s ≤ 2
    · obtain ⟨hr, hd⟩ := ih a y (acc + s) (by linarith) hle2
        ((warpedConeDist_triangle S ht a x y).trans (by linarith)) hl_all
      simp only [List.getLastD_cons, chainCost]; exact ⟨hr, by linarith⟩
    · obtain ⟨hr1, hd1⟩ := hstep_le1 a x (hax.trans hacc2)
      obtain ⟨hr2, hd2⟩ := ih x y s hs_nn (by linarith) hxy_d hl_all
      simp only [List.getLastD_cons, chainCost]
      obtain ⟨w₁, hw₁⟩ := hr1.exists_walk_length_eq_dist
      obtain ⟨w₂, hw₂⟩ := hr2.exists_walk_length_eq_dist
      have htri_r : ((warpedConeGraph hS ht N).dist (f a) (f (l.getLastD y)) : ℝ) ≤
          ((warpedConeGraph hS ht N).dist (f a) (f x) : ℝ) +
            ((warpedConeGraph hS ht N).dist (f x) (f (l.getLastD y)) : ℝ) := by
        exact_mod_cast (by simpa [hw₁, hw₂] using
          (warpedConeGraph hS ht N).dist_le (w₁.append w₂))
      exact ⟨hr1.trans hr2, by linarith⟩

private lemma warpedConeDist_le_four_mul_walk_length {S : Finset Γ} (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    {t : ℝ} (ht : 0 ≤ t) {N : Finset M} :
    ∀ {u v : {a : M // a ∈ N}} (w : (warpedConeGraph hS ht N).Walk u v),
      warpedConeDist S t u.1 v.1 ≤ 4 * (w.length : ℝ)
  | _, _, .nil => by simp [warpedConeDist_self S ht]
  | u, v, .cons (v := z) hadj w => by
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [warpedConeDist_triangle S ht u.1 z.1 v.1,
      warpedConeDist_le_four_mul_walk_length hS ht w, hadj.2]

lemma warpedConeGraph_connected_and_qi {S : Finset Γ} (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    {t : ℝ} (ht : 0 < t) (hLen : IsLengthChainSpace M) {N : Finset M} (hN : N.Nonempty)
    {r : ℝ} (hr_t : t * r ≤ 1) (hcov : ∀ x : M, ∃ v ∈ N, dist x v < r) :
    ∃ hconn : (warpedConeGraph hS ht.le N).Connected,
      @Metric.IsQuasiIsometry (WarpedConeSpace M S t) {a : M // a ∈ N}
        (pseudoMetricSpaceWarpedCone hS ht.le) (pseudoMetricSpaceOfConnected hconn) 4 1
        (fun x ↦ voronoiAssign N hN (ofWarpedConeSpace S t x)) := by
  let f : M → {a : M // a ∈ N} := voronoiAssign N hN
  have hf_close (x : M) : warpedConeDist S t x (f x).1 ≤ 1 :=
    (warpedConeDist_le_mul_dist S ht.le x (f x).1).trans ((mul_le_mul_of_nonneg_left
      (Metric.mem_ball.mp (voronoiCell_subset_ball hcov (f x)
        ((voronoiAssign_eq_iff N hN x _).mp rfl))).le ht.le).trans hr_t)
  have hreach_and_ub (x y : M) :
      (warpedConeGraph hS ht.le N).Reachable (f x) (f y) ∧
        ((warpedConeGraph hS ht.le N).dist (f x) (f y) : ℝ) ≤ warpedConeDist S t x y + 1 := by
    have hne : {c : ℝ | ∃ (n : ℕ) (p : Fin (n + 1) → M), p 0 = x ∧ p (Fin.last n) = y ∧
        c = ∑ k : Fin n, warpedConeStepCost S t (p k.castSucc) (p k.succ)}.Nonempty :=
      ⟨warpedConeStepCost S t x y, 1, ![x, y], rfl, rfl, by simp⟩
    have hreach_eps (ε : ℝ) (hε : 0 < ε) :
        (warpedConeGraph hS ht.le N).Reachable (f x) (f y) ∧
          ((warpedConeGraph hS ht.le N).dist (f x) (f y) : ℝ) ≤
            warpedConeDist S t x y + 2 * ε + 1 := by
      have hlt_inf : sInf {c : ℝ | ∃ (n : ℕ) (p : Fin (n + 1) → M), p 0 = x ∧
          p (Fin.last n) = y ∧ c = ∑ k : Fin n, warpedConeStepCost S t (p k.castSucc) (p k.succ)} <
            warpedConeDist S t x y + ε := by
        rw [← warpedConeDist_def]; exact lt_add_of_pos_right _ hε
      obtain ⟨_, ⟨n, p, hp0, hpn, rfl⟩, hc_lt⟩ := exists_lt_of_csInf_lt hne hlt_inf
      obtain ⟨l, hl_last, hl_cost⟩ := finChain_to_list (warpedConeStepCost S t) n p
      obtain ⟨q, hq_last, hq_all, hq_cost⟩ := refine_warpedConeList S ht hLen (p 0) l hε
      obtain ⟨hr, hd⟩ := graphDist_le_of_unit_step_list hS ht.le f hf_close q (p 0) (p 0) 0
        le_rfl (by norm_num) (by simp [warpedConeDist_self S ht.le]) hq_all
      rw [hq_last, hl_last, hp0, hpn] at hr hd; rw [hp0] at hq_cost hl_cost
      exact ⟨hr, by linarith⟩
    exact ⟨(hreach_eps 1 zero_lt_one).1, le_of_forall_pos_le_add fun ε hε ↦ by
      linarith [(hreach_eps (ε / 2) (half_pos hε)).2]⟩
  have hconn : (warpedConeGraph hS ht.le N).Connected := by
    have : Nonempty {a : M // a ∈ N} := ⟨⟨hN.choose, hN.choose_spec⟩⟩
    exact SimpleGraph.Connected.mk fun u v ↦ by
      simpa only [f, voronoiAssign_self N hN] using (hreach_and_ub u.1 v.1).1
  refine ⟨hconn, ⟨by norm_num, zero_le_one, fun x y ↦ ⟨?_, ?_⟩⟩, fun v ↦ ?_⟩
  · change (4 : ℝ)⁻¹ * warpedConeDist S t (ofWarpedConeSpace S t x) (ofWarpedConeSpace S t y) - 1 ≤
      ((warpedConeGraph hS ht.le N).dist (f (ofWarpedConeSpace S t x))
        (f (ofWarpedConeSpace S t y)) : ℝ)
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist
      (f (ofWarpedConeSpace S t x)) (f (ofWarpedConeSpace S t y))
    have hwalk := hw ▸ warpedConeDist_le_four_mul_walk_length hS ht.le w
    have hfy :
        warpedConeDist S t (f (ofWarpedConeSpace S t y)).1 (ofWarpedConeSpace S t y) ≤ 1 := by
      rw [warpedConeDist_symm hS ht.le]; exact hf_close _
    linarith [warpedConeDist_triangle S ht.le (ofWarpedConeSpace S t x)
        (f (ofWarpedConeSpace S t x)).1 (ofWarpedConeSpace S t y),
      warpedConeDist_triangle S ht.le (f (ofWarpedConeSpace S t x)).1
        (f (ofWarpedConeSpace S t y)).1 (ofWarpedConeSpace S t y),
      hf_close (ofWarpedConeSpace S t x)]
  · change ((warpedConeGraph hS ht.le N).dist (f (ofWarpedConeSpace S t x))
        (f (ofWarpedConeSpace S t y)) : ℝ) ≤
      4 * warpedConeDist S t (ofWarpedConeSpace S t x) (ofWarpedConeSpace S t y) + 1
    linarith [(hreach_and_ub (ofWarpedConeSpace S t x) (ofWarpedConeSpace S t y)).2,
      warpedConeDist_nonneg S ht.le (ofWarpedConeSpace S t x) (ofWarpedConeSpace S t y)]
  · refine ⟨toWarpedConeSpace S t v.1, ?_⟩
    change ((warpedConeGraph hS ht.le N).dist (f v.1) v : ℝ) ≤ 1
    rw [show f v.1 = v from voronoiAssign_self N hN v, SimpleGraph.dist_self, Nat.cast_zero]
    exact zero_le_one

end WarpedConeGraphHelpers

end NetsAndVoronoi

end BanachPropertyT
